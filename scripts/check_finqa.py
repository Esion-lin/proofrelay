"""Reconvert two fresh model-backed financial-report workflows with both source keys."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess

R=Path(__file__).resolve().parents[1]
bin=R/"target/release/proofrelay-converter-v15"
env=dict(os.environ,RAYON_NUM_THREADS="4")
out=R/"runs/review-finqa-conversion";out.mkdir()
def run(*args):
    p=subprocess.run([bin,*map(str,args)],env=env,text=True,capture_output=True)
    if p.returncode: raise RuntimeError(f"{args[0]}: {p.stderr}")
    return json.loads(p.stdout) if p.stdout.lstrip().startswith("{") else {}
cases=[]
for topology in ("balanced","ladder"):
    case=R/"runs"/("review-finqa-"+topology)
    e=json.loads((case/"execution.json").read_bytes());n=len(e["events"])
    d=out/topology;d.mkdir();a=d/"archive";shutil.copytree(case/"bundle",a)
    shutil.copy2(case/"source-approval-descriptor.json",a/"source-approval-descriptor.json");run("cache-source",a)
    receiver=d/"receiver";(receiver/"params").mkdir(parents=True)
    for f in ["expected.json","policy.json","seals.json","params/local.vk"]:shutil.copy2(a/f,receiver/f)
    k=R/"runs/benchmark/keys32";kr=R/"runs/role-finality-v1/keys32";issuer=case/"issuer-private"
    run("bridge-prove",a,n,k,d/"immediate");run("bridge-capture",a,n,k,issuer,d/"record.json")
    immediate=run("bridge-verify",receiver,n,k,d/"record.json",d/"immediate")
    run("packet-finality","prove",a,n,kr,d/"source");run("packet-finality","capture",a,n,kr,issuer,d/"root.json")
    src=run("packet-finality","check",receiver,kr,d/"root.json",d/"source")
    run("packet-finality","attest-native",a,kr,d/"root.json",issuer,d/"native.json")
    split=run("packet-finality","verify-native",receiver,kr,d/"root.json",d/"source",d/"native.json")
    policy=d/"policy.json";history=d/"board.json"
    policy.write_text(json.dumps({"start":0,"window":10,"eager_roles":[1]}))
    history.write_text(json.dumps({"tip":10,"registered_at":0,"checkpoint_id":src["checkpoint_id"],"events":[]}))
    run("packet-finality","multi-export",a,n,32,policy,d/"worker.bin")
    role=run("packet-finality","multi",receiver,kr,d/"root.json",d/"source",policy,history,d/"worker.bin")
    assert split["view"]==role["view"]==src["view"]
    assert int.from_bytes(bytes.fromhex(split["view"]),"little")==int(immediate["certified_view_root"])
    assert split["execution_authorized"] and role["execution_authorized"] and immediate["private_computation_authorized"]
    tasks=json.loads((case/"task-manifest.json").read_bytes())
    cases.append({"topology":topology,"ids":[t["record"]["id"] for t in tasks["tasks"]],
        "events":n,"calls":e["actual_model_calls"],"correct":e["correct_model_answers"],"total":e["final_value"],
        "reference_total":e["reference_total"],"framework":e["framework_version"],"dataset_sha256":tasks["dataset_sha256"],
        "source_sha256":hashlib.sha256((d/"source/source.bin").read_bytes()).hexdigest(),
        "immediate":immediate,"native":split,"selective":role})
    print(topology,flush=True)
(R/"results/finqa-review-nov25.json").write_text(json.dumps(cases,indent=2))
