"""Paired payer-level issuance and cold/ready verification of public Olas reconciliation."""
import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from olas_records import V, canonical, digest, reconcile, lag, load_approved

B=V/"target/release/proofrelay-converter-v15"
ENV=dict(os.environ,RAYON_NUM_THREADS="4",LANGSMITH_TRACING="false",LANGCHAIN_TRACING_V2="false")
ISSUER=V/"runs/large-agents/tasks-8-balanced-rep-0/issuer-private"
METHODS=("direct","compact","aggregate_bridge","native_endorsed")
STAGES={"direct":["pack","sign"],"compact":["pack","capture"],"aggregate_bridge":["prove","capture"],
        "native_endorsed":["packet_capture","packet_prove","attest"]}
def dump(path,obj):
    path.write_bytes(canonical(obj)+b"\n")
def process_group(commands):
    children=[]
    start=time.perf_counter_ns()
    with tempfile.TemporaryDirectory() as tmp:
        for i,cmd in enumerate(commands):
            path=Path(tmp)/str(i)
            with path.open("w") as f:
                child=subprocess.Popen(list(map(str,cmd)),stdout=f,stderr=subprocess.STDOUT,env=ENV)
            children.append((child,path))
        usage=[]
        for child,path in children:
            _,status,r=os.wait4(child.pid,0);child.returncode=os.waitstatus_to_exitcode(status)
            usage.append((r,path,child))
        wall=(time.perf_counter_ns()-start)/1e6
        outputs=[]
        for _,path,child in usage:
            data=path.read_text()
            if child.returncode:raise RuntimeError(data[-2300:])
            try: outputs.append(json.loads(data))
            except json.JSONDecodeError: outputs.append({"success":True})
        return {"ms":wall,"cpu_ms":sum(1000*(r.ru_utime+r.ru_stime) for r,_,_ in usage)},outputs
def single(*args):return process_group([[B,*args]])[0]
def packet_wire(archive,n):
    wire=bytearray()
    for i in range(n):
        p=json.loads((archive/f"packets/event-{i}.json").read_bytes())
        xs=[bytes.fromhex(s) for s in p["public"]]
        vals=[int.from_bytes(v,"little") for v in xs]
        fork=vals[0]==0 and vals[7]==1
        wire.append(vals[0]|(128 if fork else 0));wire.extend(vals[1].to_bytes(2,"little"))
        if fork:wire.extend(vals[j] for j in (12,13,14,15,16,17,21,22))
        for j in (10,11,23,24,25):wire.extend(xs[j])
        wire.extend(bytes.fromhex(p["proof"]))
    return bytes(wire)
def pack(archive,n,path):
    start=time.perf_counter_ns();cpu=time.process_time_ns()
    path.write_bytes(packet_wire(archive,n))
    return {"cpu_ms":(time.process_time_ns()-cpu)/1e6,"ms":(time.perf_counter_ns()-start)/1e6}
def receiver(src,dst,n):
    (dst/"params").mkdir(parents=True)
    for f in ("policy.json","expected.json",f"expected-{n}.json","seals.json","params/local.vk","params/program.json","approved-source.json"):
        shutil.copy2(src/f,dst/f)
def setup(archive,n,cap,prog,root,mode):
    k=root/f"{mode}-{cap}-{prog}"
    if k.exists():return k
    base=V/("runs/benchmark" if mode=="bridge" else "runs/role-finality-v1")/f"keys{cap}"
    if base.is_dir() and json.loads((base/"manifest.json").read_bytes())["bounds"]=={"events":cap,"program":prog}:
        return base
    args=["bridge-setup"] if mode=="bridge" else ["packet-finality","setup"]
    single(*args,archive,n,cap,prog,k)
    return k
def issue(payer,d):
    cmd=[sys.executable,V/"scripts/run_grounded_agents.py","--output",d/"issued","--binary",B,
         "--issuer",ISSUER,"--olas-payer",payer,"--agents","1"]
    start=time.perf_counter();subprocess.run(list(map(str,cmd)),check=True,env=ENV)
    dump(d/"issuance.json",{"wall_ms":1000*(time.perf_counter()-start)})
def measure(d,service,groups,payer,w,reps):
    origin=d/"issued";a=origin/"bundle";issuer=origin/"issuer-private"
    exe=json.loads((origin/"execution.json").read_bytes());n=len(exe["events"]);m=len(groups[payer])
    assert n==3*m-2 and exe["actual_model_calls"]==0 and exe["final_value"]==sum(map(lag,groups[payer]))
    last=exe["events"][-1]
    event=json.loads((origin/f"owners/{last['role']}/event-{n-1}.json").read_bytes())
    assert event["values"][3]==exe["final_value"]
    opening=d/"output.bin";opening.write_bytes(exe["final_value"].to_bytes(4,"little")+bytes.fromhex(event["salts"][3]))
    cap=1<<(n-1).bit_length();p=1<<(2*m-2).bit_length()
    k=setup(a,n,cap,p,w,"bridge");pk=setup(a,n,cap,p,w,"packet")
    shutil.copy2(origin/"source-approval-descriptor.json",a/"source-approval-descriptor.json")
    single("cache-source",a)
    clients=[d/f"client-{i}" for i in range(2)]
    for c in clients: receiver(a,c,n)
    archive_digest=digest([json.loads((a/f"packets/event-{i}.json").read_bytes()) for i in range(n)])
    trials=[]; agreed=None
    for rep in range(reps):
        out=d/f"trial-{rep}";out.mkdir();wire=out/"compact.bin";record=out/"record.json";source=out/"source";pc=out/"checkpoint.json"
        cert=out/"certificate";native=out/"native.json";verdict=out/"verdict.json"
        prep={"pack":pack(a,n,wire)}
        assert wire.read_bytes()==(a/f"compact-{n}.bin").read_bytes()
        operations={
            "sign":["delegated-verdict","issue",clients[0],n,cap,p,wire,issuer,verdict],
            "capture":["bridge-capture",a,n,k,issuer,record],"prove":["bridge-prove",a,n,k,cert],
            "packet_capture":["packet-finality","capture",a,n,pk,issuer,pc],
            "packet_prove":["packet-finality","prove",a,n,pk,source],
            "attest":["packet-finality","attest-native",a,pk,pc,issuer,native]}
        # Rotate expensive producers; packet capture must precede native endorsement.
        order=list(operations);order=order[rep:]+order[:rep]
        if order.index("attest")<order.index("packet_capture"):order.remove("attest");order.append("attest")
        for stage in order:prep[stage]=single(*operations[stage])
        def command(method,c):
            return [B,"verify-disclosed",opening,*{"direct":["delegated-verdict","verify",c,n,cap,p,verdict],
                "compact":["bridge-baseline-compact",c,n,k,record,wire],
                "aggregate_bridge":["bridge-verify",c,n,k,record,cert],
                "native_endorsed":["packet-finality","verify-native",c,pk,pc,source,native]}[method]]
        reads={}
        for idx,method in enumerate(METHODS[rep%4:]+METHODS[:rep%4]):
            reads[method]={}
            for num in ((2,1) if (rep+idx)%2 else (1,2)):
                clock,outputs=process_group([command(method,c) for c in clients[:num]])
                for o in outputs:
                    if method=="native_endorsed":
                        assert o["execution_authorized"];view=str(int.from_bytes(bytes.fromhex(o["view"]),"little"));arch=None
                    else:
                        view=o["view"] if method=="direct" else o["certified_view_root"];arch=o["archive_root"]
                        if method=="direct":assert o["execution_authorized"]
                    if agreed is None:agreed=(None,view)
                    assert agreed[1]==view
                    if arch:
                        if agreed[0] is None:agreed=(arch,view)
                        assert agreed[0]==arch
                reads[method][num]=clock
        traffic={"direct":verdict.stat().st_size,"compact":record.stat().st_size+wire.stat().st_size,
            "aggregate_bridge":record.stat().st_size+sum((cert/f).stat().st_size for f in ("source.bin","aggregate.bin","outputs.json")),
            "native_endorsed":pc.stat().st_size+native.stat().st_size+sum((source/f).stat().st_size for f in ("source.bin","view.bin","counts.bin"))}
        traffic={m:amount+opening.stat().st_size for m,amount in traffic.items()}
        trials.append({"preparation":prep,"client_groups":reads,"bytes_per_client":traffic})
    result={"payer":payer,"service_id":service,"fulfilled_pairs":m,"packet_events":n,"sum_delivery_blocks":exe["final_value"],"packet_archive_sha256":archive_digest,
        "archive_root":agreed[0],"view":agreed[1],"bounds":[cap,p],"import_wall_ms":json.loads((d/"issuance.json").read_bytes())["wall_ms"],"trials":trials}
    dump(d/"observations.json",result);print("measured payer service",service,flush=True)
    return result
def main():
    parser=argparse.ArgumentParser();parser.add_argument("phase",choices=["issue","measure"]);parser.add_argument("output",type=Path)
    parser.add_argument("--reps",type=int,default=3);args=parser.parse_args()
    data=load_approved();groups=reconcile(data)
    registered={x["multisig"]:x["serviceId"] for x in data["registrations"]["payers"]}
    registered_workers={x["mech"] for x in data["registrations"]["workers"]}
    assert groups.keys()<=registered.keys()
    assert all(p["delivery"]["worker"] in registered_workers for pairs in groups.values() for p in pairs)
    w=args.output.resolve();w.mkdir(parents=True,exist_ok=True)
    for payer,service in sorted(registered.items(),key=lambda x:int(x[1])):
        if payer not in groups:continue
        d=w/f"service-{service}";d.mkdir(exist_ok=True)
        if args.phase=="issue":
            if not (d/"issuance.json").exists():issue(payer,d)
        elif not (d/"observations.json").exists():measure(d,service,groups,payer,w,args.reps)
if __name__=="__main__":main()
