"""Post-hoc paired role-coverage experiment on existing public workflow packets.
Run with the envelope release build. Output roots must be fresh, except for completed setup files.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--bin", type=Path, default=ROOT/"target/release/proofrelay-converter-v15")
parser.add_argument("--work", type=Path, default=ROOT/"runs/role-finality-v1")
parser.add_argument("--results", type=Path, default=ROOT/"results/role-finality-v1")
parser.add_argument("--reuse-proofs", action="store_true", help="Recheck matching retained keys, proofs and openings when only the board interface changes.")
args = parser.parse_args()
env = dict(os.environ, RAYON_NUM_THREADS="4")
work, results = args.work, args.results
work.mkdir(parents=True, exist_ok=True)
results.mkdir(parents=True, exist_ok=True)
cases = sorted((ROOT/"runs/benchmark").glob("tasks-*"), key=lambda p:(int(p.name.split("-")[1]),p.name))

def dump(path, obj):
    path.write_text(json.dumps(obj, indent=2)+"\n")

def read(path):
    return json.loads(path.read_bytes())

def run(*cmd, fail=False):
    start = time.perf_counter()
    proc = subprocess.run([args.bin, "packet-finality", *map(str,cmd)], capture_output=True, text=True, env=env)
    ms = (time.perf_counter()-start)*1000
    if fail:
        if proc.returncode == 0:
            raise AssertionError(f"unexpected acceptance: {cmd[0]}")
        return {"rejected":True,"reason":proc.stderr.strip()[-220:]}
    if proc.returncode:
        raise RuntimeError(f"{cmd[0]}: {proc.stderr}")
    report = json.loads(proc.stdout)
    return dict(report, wall_ms=ms)

def history(path, slots, checkpoint_id, tip=20):
    obj={"checkpoint_id":checkpoint_id,"registered_at":10,"tip":tip,"events":[{"height":11,"opening":s.hex()} for s in slots]}
    dump(path, obj)

def policy(path, roles):
    dump(path, {"start":10,"window":10,"eager_roles":roles})

def measure(case):
    archive,receiver=case/"archive",case/"receiver"
    n=read(receiver/"expected.json")["steps"]; cap=1<<(n-1).bit_length()
    p=cap//2; keys=work/f"keys{cap}"
    if not keys.exists():
        dump(work/f"setup{cap}.json",run("setup",archive,n,cap,p,keys))
    dest=work/case.name
    dest.mkdir(exist_ok=args.reuse_proofs)
    rec,cert,opened=dest/"record.json",dest/"certificate",dest/"openings"
    issuer=ROOT/"runs/large-agents"/case.name/"issuer-private"
    out={"case":case.name,"n":n,"b":cap,"setup":read(work/f"setup{cap}.json")}
    vk=keys/"source.vk"
    out["source_vk_sha256"]=hashlib.sha256(vk.read_bytes()).hexdigest()
    if args.reuse_proofs:
        older=read(results/f"{case.name}.json")
        if older["case"]!=case.name or older["source_vk_sha256"]!=out["source_vk_sha256"]:
            raise ValueError("retained case or setup differs")
        for field in ("prove","capture","open_all"):
            out[field]=older[field]
    else:
        out["prove"]=run("prove",archive,n,keys,cert)
        out["capture"]=run("capture",archive,n,keys,issuer,rec)
        out["open_all"]=run("open-all",archive,n,cap,opened)
    out["source_only"]=run("check",receiver,keys,rec,cert)
    assert out["source_only"]["execution_authorized"] is False
    out["full_eager"]=run("full-check",archive,keys,rec,cert)
    role=[int.from_bytes(bytes.fromhex(read(archive/f"packets/event-{i}.json")["public"][3]),"little") for i in range(n)]
    assert out["source_only"]["role_counts"]==[role.count(i) for i in range(16)]
    core=sum(f.stat().st_size for f in cert.iterdir())+rec.stat().st_size
    out["checkpoint_and_source_bytes"]=core
    profiles={}
    for name, roles in [("worker",[1]),("coordinator",[0])]:
        pol,hist,scan=dest/f"{name}.policy.json",dest/f"{name}.history.json",dest/f"{name}.scan"
        selected=[i for i,r in enumerate(role) if r in roles]
        assert selected
        blobs=[(opened/f"{i}.bin").read_bytes() for i in selected]
        policy(pol,roles); history(hist,[],out["source_only"]["checkpoint_id"])
        sparse=dest/f"{name}.openings.bin"
        sparse.write_bytes(b"".join(blobs))
        export={"wire_bytes":scan.stat().st_size} if args.reuse_proofs else run("scan-export",archive,n,pol,scan)
        paths={"select":sparse,"scan":scan}
        for method in ["multi","leaf-scan"]:
            transport=dest/f"{name}.{method}.bin"
            if not transport.exists():run(method+"-export",archive,n,cap,pol,transport)
            paths[method]=transport
        methods=list(paths)
        samples={method:[] for method in methods}
        for j in range(len(methods)):
            for method in methods[j:]+methods[:j]:
                res=run(method,receiver,keys,rec,cert,pol,hist,paths[method])
                assert res["covered_required"]==len(selected) and res["execution_authorized"]
                samples[method].append(res)
        profiles[name]={"required":len(selected),"single_opening_bytes":len(blobs[0]),
                        "binary_opening_payload_bytes":sum(map(len,blobs)),
                        "json_board_history_bytes":hist.stat().st_size,"binary_scan_bytes":export["wire_bytes"],
                        "payload_bytes":{k:v.stat().st_size for k,v in paths.items()},"measurements":samples}
    out["profiles"]=profiles
    dump(results/f"{case.name}.json",out)

if __name__=="__main__":
    for case in cases:
        measure(case)
        print(case.name,flush=True)
    dump(results/"population.json",{"cases":[c.name for c in cases],"model_calls_added":0,
         "repetitions_per_policy_method":4,"threads":4,"binary_sha256":hashlib.sha256(args.bin.read_bytes()).hexdigest(),
         "population":"All twelve retained v25 workflows, post-hoc conversion only."})
