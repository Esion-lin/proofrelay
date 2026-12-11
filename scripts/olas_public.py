"""Replay the disclosed payer outputs using public evidence, or prepare the allowlisted fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from olas_records import APPROVED_EVENTS, FIX, V, canonical, lag, load_approved, reconcile

B=V/"target/release/proofrelay-converter-v15"
def checked_manifest(data,payer,pairs,manifest,expected):
    tasks=[dict(role=1,family="OlasDeliveryBlocks",record=p,expected=lag(p)) for p in pairs]
    if (manifest["version"]!="ProofRelay/olas-payer-delivery-lag/v1" or manifest["payer"]!=payer
        or manifest["closing_block"]!=data["last_hash"] or manifest["snapshot_sha256"]!=APPROVED_EVENTS
        or manifest["tasks"]!=tasks or manifest["chain"]!=137 or manifest["market"]!=data["market"]
        or (manifest["first"],manifest["last"])!=(data["first"],data["last"])):
        raise ValueError("payer obligation list differs from approved original records")
    h=hashlib.sha256(b"ProofRelay/task-manifest/v1\0"+canonical(manifest)).digest()
    if expected["program_nonce"]!=(h[:31]+b"\0").hex():raise ValueError("unbound manifest")
def copyfiles(src,dst,files):
    for name in files:
        (dst/name).parent.mkdir(exist_ok=True,parents=True)
        shutil.copy2(src/name,dst/name)
def package(w):
    dest=FIX/"certificates";dest.mkdir(exist_ok=True)
    for d in sorted(w.glob("service-*")):
        o=json.loads((d/"observations.json").read_bytes());n=o["packet_events"];b,p=o["bounds"]
        f=dest/d.name
        copyfiles(d/"issued", f, ["task-manifest.json"])
        copyfiles(d/"client-0", f/"receiver",["expected.json",f"expected-{n}.json","policy.json","seals.json",
                                           "params/local.vk","approved-source.json","params/program.json"])
        copyfiles(d,f,["output.bin"])
        copyfiles(d/"trial-0",f,["compact.bin","verdict.json","record.json","checkpoint.json","native.json",
            "certificate/aggregate.bin","certificate/outputs.json","certificate/source.bin",
            "source/counts.bin","source/view.bin","source/source.bin"])
        for mode,base,files in [("bridge","benchmark",["manifest.json","source.vk","aggregate.vk"]),
                                ("packet","role-finality-v1",["manifest.json","source.vk"])]:
            k=w/f"{mode}-{b}-{p}"
            if not k.exists(): k=V/"runs"/base/f"keys{b}"
            copyfiles(k,dest/"keys"/f"{mode}-{b}-{p}",files)
        (f/"case.json").write_bytes(canonical({k:o[k] for k in ("payer","bounds","packet_events","archive_root","view")})+b"\n")

def replay():
    data=load_approved();groups=reconcile(data);cert=FIX/"certificates";verified=[];neg=[]
    for f in sorted(cert.glob("service-*")):
        case=json.loads((f/"case.json").read_bytes());payer=case["payer"];pairs=groups[payer];b,p=case["bounds"];n=case["packet_events"]
        manifest=json.loads((f/"task-manifest.json").read_bytes());recv=f/"receiver";expected=json.loads((recv/"expected.json").read_bytes())
        checked_manifest(data,payer,pairs,manifest,expected)
        assert len(pairs)*3-2==n
        raw=(f/"output.bin").read_bytes()
        if len(raw)!=36 or int.from_bytes(raw[:4],"little")!=sum(map(lag,pairs)):raise ValueError("different public audit result")
        bk=cert/"keys"/f"bridge-{b}-{p}";rk=cert/"keys"/f"packet-{b}-{p}"
        commands=[["delegated-verdict","verify",recv,n,b,p,f/"verdict.json"],
                  ["bridge-baseline-compact",recv,n,bk,f/"record.json",f/"compact.bin"],
                  ["bridge-verify",recv,n,bk,f/"record.json",f/"certificate"],
                  ["packet-finality","verify-native",recv,rk,f/"checkpoint.json",f/"source",f/"native.json"]]
        def run(args,opening):return subprocess.run([B,"verify-disclosed",opening,*map(str,args)],
            capture_output=True,env=dict(os.environ,RAYON_NUM_THREADS="4"))
        for cmd in commands:
            r=run(cmd,f/"output.bin");r.check_returncode();o=json.loads(r.stdout)
            if "archive_root" in o:assert o["archive_root"]==case["archive_root"]
            view=o.get("certified_view_root",o.get("view"))
            if cmd[0]=="packet-finality":view=str(int.from_bytes(bytes.fromhex(view),"little"))
            assert view==case["view"]
        if not verified:
            with tempfile.TemporaryDirectory() as tmp:
                bad=Path(tmp)/"changed.bin";bad.write_bytes((1+int.from_bytes(raw[:4],"little")).to_bytes(4,"little")+raw[4:])
                for cmd in commands:
                    r=run(cmd,bad);assert r.returncode and b"output opening rejected" in r.stderr
                    neg.append(cmd[0]+"-changed-output")
            for label in ("omit","duplicate","mispaired-genuine-delivery","amount"):
                wrong=json.loads(json.dumps(manifest))
                if label=="omit":wrong["tasks"].pop()
                elif label=="duplicate":wrong["tasks"][1]=wrong["tasks"][0]
                elif label=="amount":wrong["tasks"][0]["expected"]+=1
                else:wrong["tasks"][0]["record"]["delivery"]=wrong["tasks"][1]["record"]["delivery"]
                try:checked_manifest(data,payer,pairs,wrong,expected)
                except ValueError:neg.append(label)
                else:raise ValueError("altered obligations accepted")
        verified.append(payer)
    assert set(verified)==set(groups)
    return {"accounts":len(verified),"verified_certificates":len(verified)*4,"accepted_outputs_match_origin":True,"negative_controls":neg}
if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--package",type=Path);args=parser.parse_args()
    if args.package:package(args.package)
    print(json.dumps(replay(),indent=2))
