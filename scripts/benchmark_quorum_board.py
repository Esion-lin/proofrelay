"""Publish and consume ProofRelay checkpoints on a fresh, three-process etcd cluster."""
import argparse
import base64
from contextlib import ExitStack, contextmanager
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
import urllib.request

V = Path(__file__).resolve().parents[1]
rust = V / "target/release/proofrelay-converter-v15"
env = dict(os.environ, GOMAXPROCS="2", RAYON_NUM_THREADS="4")
role = V / "runs/role-finality-v1"
http = urllib.request.build_opener(urllib.request.ProxyHandler({}))

def compact(value):
    return json.dumps(value, separators=(",", ":")).encode()

def encode(data):
    return base64.b64encode(data).decode()

def post(endpoint, method, data):
    request = urllib.request.Request(endpoint + method, data=compact(data),
                                     headers={"Content-Type": "application/json"})
    with http.open(request, timeout=8) as response:
        return json.load(response)

def create(endpoint, key, value):
    k = encode(key.encode())
    return post(endpoint, "/v3/kv/txn", {"compare":[{"key":k,"target":"VERSION","version":"0","result":"EQUAL"}],
                "success":[{"request_put":{"key":k,"value":encode(value)}}]})

def read(endpoint, prefix):
    return post(endpoint, "/v3/kv/range", {"key":encode(prefix.encode()),
                "range_end":encode(prefix[:-1].encode()+bytes([ord(prefix[-1])+1])),
                "serializable":False})

def timed(op, *args):
    t = time.perf_counter_ns()
    result = op(*args)
    return result, (time.perf_counter_ns()-t)/1e6

def run(*args):
    return json.loads(subprocess.check_output([rust, "packet-finality", *map(str,args)], env=env))

def stop(process):
    if process.poll() is None:
        process.terminate()
        try: process.wait(timeout=8)
        except subprocess.TimeoutExpired: process.kill(); process.wait()

def packet_publication(record, cert, packets):
    return compact({"record":encode(record.read_bytes()),
            "certificate":{f:encode((cert/f).read_bytes()) for f in ("counts.bin","view.bin","source.bin")},
            "packets":[json.loads(p.read_bytes()) for p in packets]})

def trial(tmp, case, bad, nodes):
    archived = role / "role-coverage-controls/changed" if bad else role / case
    bench = V/"runs/benchmark"/case
    archive = archived/"archive" if bad else bench/"archive"
    packets = sorted((archive/"packets").glob("event-*.json"),key=lambda p:int(p.stem.split("-")[1]))
    n = len(packets); cap = 1 << (n-1).bit_length(); keys = role / f"keys{cap}"
    cert = archived/"certificate"; receiver = bench/"receiver"; record = archived/"record.json"
    checkpoint = run("check", receiver, keys, record, cert)["checkpoint_id"]
    # Independent lookup key. A recorder cannot create a different slot by changing the packet root.
    expected=json.loads((receiver/"expected.json").read_bytes())
    signer=bytes.fromhex(json.loads((receiver/"policy.json").read_bytes())["authority"])
    session=bytes.fromhex(expected["session"])
    assert len(signer)==32 and len(session)==32
    slot=hashlib.sha256(b"ProofRelay/board/session-slot/v1"+signer+session).hexdigest()
    prefix=f"/proofrelay/{slot}/"
    payload=packet_publication(record,cert,packets)
    ack, publish_ms = timed(create,nodes[0],prefix+"archive",payload)
    assert ack.get("succeeded"); reg = int(ack["header"]["revision"])
    assert not create(nodes[1],prefix+"archive",b"replacement").get("succeeded",False)
    other=None
    if bad:
        honest=role/case
        other=run("check",receiver,keys,honest/"record.json",honest/"certificate")["checkpoint_id"]
        assert other!=checkpoint
        original_packets=[bench/"archive/packets"/f"event-{i}.json" for i in range(n)]
        other_payload=packet_publication(honest/"record.json",honest/"certificate",original_packets)
        assert not create(nodes[1],prefix+"archive",other_payload).get("succeeded",False)
    reply, fetch_ms = timed(read,nodes[1],prefix+"archive")
    [entry]=reply["kvs"]
    assert entry["key"]==encode((prefix+"archive").encode()) and int(entry["version"])==1
    retrieved=base64.b64decode(entry["value"]); assert retrieved==payload
    data = json.loads(retrieved); local = tmp / checkpoint; shutil.copytree(receiver,local)
    pdir = local/"packets"; pdir.mkdir()
    for i, packet in enumerate(data["packets"]):
        (pdir/f"event-{i}.json").write_bytes(compact(packet))
    cdir=local/"cert";cdir.mkdir()
    for f in ("counts.bin","view.bin","source.bin"):
        (cdir/f).write_bytes(base64.b64decode(data["certificate"][f]))
    rec=local/"record.json";rec.write_bytes(base64.b64decode(data["record"]))
    assert run("check",receiver,keys,rec,cdir)["checkpoint_id"]==checkpoint
    monitor_ms=None; challenge_ms=None; audit_ms=None
    if bad:
        opening=local/"objection"; run("open",local,n,cap,9,opening)
        assert not run("judge",local,keys,rec,opening)["native_valid"]
        sent,challenge_ms=timed(create,nodes[1],prefix+"events/9",opening.read_bytes())
        assert sent.get("succeeded")
    else:
        _,monitor_ms=timed(run,"full-check",local,keys,rec,cdir)
        def audit_projection():
            # The aggregate-side projection record is deliberately absent from the receiver.
            command=[rust,"bridge-verify-from-packets",local,str(n),V/"runs/benchmark"/f"keys{cap}",
                     keys,rec,bench/"certificate"]
            return json.loads(subprocess.check_output(list(map(str,command)),env=env))
        checked,audit_ms=timed(audit_projection)
        source=run("check",receiver,keys,rec,cdir)
        assert int(checked["certified_view_root"])==int.from_bytes(bytes.fromhex(source["view"]),"little")
        assert checked["private_computation_authorized"] and not checked["projection_signature_required"]
    # Three controlled ledger revisions form the window, solely to exercise ordering.
    # These test ticks have no relationship to elapsed operational monitoring time.
    for i in range(3):
        assert create(nodes[0],prefix+f"tick/{i}",b"1").get("succeeded")
    events, history_ms=timed(read,nodes[1],prefix+"events/")
    ordered=sorted(events.get("kvs",[]),key=lambda e:int(e["create_revision"]))
    hist={"checkpoint_id":checkpoint,"registered_at":reg,"tip":int(events["header"]["revision"]),
          "events":[{"height":int(e["create_revision"]),"opening":base64.b64decode(e["value"]).hex()} for e in ordered]}
    policy=local/"window.json"; policy.write_bytes(compact({"start":reg,"window":3,"eager_roles":[] if bad else [1]}))
    history=local/"history.json";history.write_bytes(compact(hist))
    if bad:
        result=run("board",receiver,keys,rec,cdir,policy,history)
        assert result["state"]=="refuted" and not result["execution_authorized"]
    else:
        opening=local/"worker";run("multi-export",local,n,cap,policy,opening)
        result=run("multi",receiver,keys,rec,cdir,policy,history,opening)
        assert result["state"]=="final-monitored" and result["execution_authorized"]
    return {"case":case,"session_slot":slot,"conflicting_authenticated_checkpoint_refused":other,"negative":bad,"events":n,"checkpoint_id":checkpoint,"registered_revision":reg,
            "payload_bytes":len(payload),"payload_sha256":hashlib.sha256(payload).hexdigest(),
            "publish_ms":publish_ms,"fetch_ms":fetch_ms,"history_ms":history_ms,
            "unsigned_projection_verification_ms":audit_ms,"challenge_ms":challenge_ms,"full_monitor_ms":monitor_ms,"tip":hist["tip"],
            "challenge_revisions":[e["height"] for e in hist["events"]],"decision":result["state"]}

@contextmanager
def local_cluster(etcd, tmp):
    with ExitStack() as stack:
        with ExitStack() as sockets:
            listeners=[sockets.enter_context(socket.socket()) for _ in range(6)]
            for s in listeners: s.bind(("127.0.0.1",0))
            urls=[f"http://127.0.0.1:{s.getsockname()[1]}" for s in listeners]
        clients,peers=urls[:3],urls[3:]
        cluster=",".join(f"node{i}={p}" for i,p in enumerate(peers))
        processes=[]
        for i in range(3):
            log=stack.enter_context((tmp/f"etcd-{i}.log").open("w"))
            process=subprocess.Popen([etcd,"--name",f"node{i}","--data-dir",str(tmp/f"node{i}"),
                "--listen-client-urls",clients[i],"--advertise-client-urls",clients[i],
                "--listen-peer-urls",peers[i],"--initial-advertise-peer-urls",peers[i],
                "--initial-cluster",cluster,"--initial-cluster-token",tmp.name,"--log-level","error"],
                stdout=log,stderr=subprocess.STDOUT,env=env)
            processes.append(process);stack.callback(stop,process)
        for endpoint in clients:
            for attempt in range(60):
                try:
                    read(endpoint,"/ready/");break
                except OSError:
                    if any(p.poll() is not None for p in processes):
                        raise RuntimeError("etcd exited: "+(tmp/"etcd-0.log").read_text())
                    time.sleep(.15)
            else: raise RuntimeError("etcd quorum startup timed out")
        yield clients, processes


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--etcd", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory, local_cluster(args.etcd, Path(directory)) as (clients, processes):
        tmp = Path(directory)
        results=[]
        for name in ("tasks-64-balanced-rep-0","tasks-64-ladder-rep-1","tasks-64-balanced-rep-2"):
            results.append(trial(tmp,name,False,clients))
        stop(processes[2])
        results.append(trial(tmp,"tasks-8-balanced-rep-0",True,clients))
        report={"server":subprocess.check_output([args.etcd,"--version"],text=True).strip(),
           "binary_sha256":hashlib.sha256(args.etcd.read_bytes()).hexdigest(),"topology":"three loopback members, persistent Raft; one member stopped before negative case",
           "timing":"one HTTP/JSON gateway request per sample, including serialization, no archive reconstruction in fetch; crash-only; unauthenticated local prototype",
           "window":"three controlled write revisions; no elapsed challenge-window performance claim","observations":results}
        args.output.write_text(json.dumps(report,indent=2)+"\n");print([(r["events"],r["decision"]) for r in results])
