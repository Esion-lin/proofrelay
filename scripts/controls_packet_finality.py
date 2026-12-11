"""End-to-end decision tests using public packets. No new agent call or proof witness."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--bin",type=Path,default=root/"target/release/proofrelay-converter-v15")
parser.add_argument("--work",type=Path,default=root/"runs/role-finality-v1")
parser.add_argument("--results",type=Path,default=root/"results/role-finality-v1")
args=parser.parse_args()
case="tasks-8-balanced-rep-0"
original=root/"runs/benchmark"/case
public=original/"receiver"
honest=args.work/case
keys=args.work/"keys32"
test=args.work/"role-coverage-controls"
test.mkdir()
report={}
def call(*cmd, fails=False):
    proc=subprocess.run([args.bin,"packet-finality",*map(str,cmd)],text=True,capture_output=True,
                        env=dict(os.environ,RAYON_NUM_THREADS="4"))
    if fails:
        assert proc.returncode!=0,cmd[0]
        return {"rejected":True,"diagnostic":proc.stderr.strip()[-180:]}
    if proc.returncode: raise RuntimeError(proc.stderr)
    return json.loads(proc.stdout)

def put(path,obj): path.write_text(json.dumps(obj))
def get(path): return json.loads(path.read_bytes())
def check_state(name,archive,roles,entries,tip,expected,alter=None):
    rec,cert=archive/"record.json",archive/"certificate"
    ident=identities[archive]
    hist={"checkpoint_id":ident,"registered_at":10,"tip":tip,
          "events":[{"height":h,"opening":wire.hex()} for h,wire in entries]}
    if alter: hist.update(alter)
    hp=test/f"{name}.history.json"; pp=test/f"{name}.policy.json"
    put(hp,hist);put(pp,{"start":10,"window":10,"eager_roles":roles})
    res=call("board",public,keys,rec,cert,pp,hp,fails=expected=="reject-input")
    if expected!="reject-input": assert res["state"]==expected,(name,res)
    report[name]=res
    return res

cert=honest/"certificate"; rec=honest/"record.json"
src=original/"archive"; n=get(public/"expected.json")["steps"]
roles=[int.from_bytes(bytes.fromhex(get(src/f"packets/event-{i}.json")["public"][3]),"little") for i in range(n)]
i=roles.index(1)
good=[(honest/f"openings/{j}.bin").read_bytes() for j in range(n)]
ids=[j for j,role in enumerate(roles) if role==0]
identities={honest:call("check",public,keys,rec,cert)["checkpoint_id"]}
select=[(11,good[j]) for j in ids]
check_state("all-before-deadline",honest,[0,1],[(11,w) for w in good],11,"final-eager")
check_state("early-partial",honest,[1],[(11,good[i])],19,"pending")
check_state("required-complete",honest,[0],select,20,"final-monitored")
check_state("required-withheld",honest,[0],select[1:],20,"pending")
check_state("duplicate-cannot-cover",honest,[0],select[1:]+[select[1]],20,"pending")
check_state("other-role-cannot-cover",honest,[0],select[1:]+[(11,good[i])],20,"pending")
check_state("foreign-board",honest,[],[],20,"reject-input",{"checkpoint_id":"00"*32})
check_state("wrong-registration-height",honest,[],[],20,"reject-input",{"registered_at":9})
check_state("unsorted-board",honest,[],[(12,good[i]),(11,good[i])],20,"reject-input")
bad_path=bytearray(good[i]);bad_path[-32]^=1
res=check_state("invalid-path-no-blame",honest,[1],[(11,bad_path)],20,"pending")
assert res["ignored_invalid_openings"]==1
fake_counts=test/"permuted-counts";shutil.copytree(cert,fake_counts)
counts=bytearray((cert/"counts.bin").read_bytes());counts[:2],counts[2:4]=counts[2:4],counts[:2]
(fake_counts/"counts.bin").write_bytes(counts)
report["wrong-counts-same-total"]=call("check",public,keys,rec,fake_counts,fails=True)
# Substitute a proof from a different genuine step, retaining all approved rows.
altered=test/"changed";altered.mkdir()
archive=altered/"archive";shutil.copytree(src,archive)
row=archive/f"packets/event-{i}.json"; packet=get(row)
packet["proof"]=get(src/f"packets/event-{ids[0]}.json")["proof"];put(row,packet)
new_rec=altered/"record.json";new_cert=altered/"certificate"
issuer=root/"runs/large-agents"/case/"issuer-private"
report["changed-prove"]=call("prove",archive,n,keys,new_cert)
report["changed-capture"]=call("capture",archive,n,keys,issuer,new_rec)
report["changed-source"]=call("check",public,keys,new_rec,new_cert)
assert not report["changed-source"]["execution_authorized"]
identities[altered]=report["changed-source"]["checkpoint_id"]
report["old-source-with-new-root"]=call("check",public,keys,new_rec,cert,fails=True)
report["full-check-invalid"]=call("full-check",archive,keys,new_rec,new_cert,fails=True)
call("open-all",archive,n,32,altered/"openings")
bad=(altered/f"openings/{i}.bin").read_bytes()
report["judge-member"]=call("judge",public,keys,new_rec,altered/f"openings/{i}.bin")
assert not report["judge-member"]["native_valid"]
report["wrong-root-opening"]=call("judge",public,keys,new_rec,honest/f"openings/{i}.bin",fails=True)
# Hold the genuine source proof and the invalid captured byte string fixed.
check_state("timely-native-refutation",altered,[],[(19,bad)],20,"refuted")
check_state("sticky-refutation",altered,[],[(11,bad),(19,(altered/f"openings/{ids[0]}.bin").read_bytes())],20,"refuted")
check_state("unwatched-required-silent",altered,[1],[],20,"pending")
check_state("unwatched-optional-silent",altered,[],[],20,"final-monitored")
check_state("late-challenge",altered,[],[(20,bad)],21,"final-monitored")
# Both transports share the same board. A timely objection to a different
# role vetoes a complete directly checked selection in both clients.
for role, selected_indices in [(0,ids),(1,[i])]:
    pol=test/f"direct-{role}.policy.json";put(pol,{"start":10,"window":10,"eager_roles":[role]})
    scan=test/f"direct-{role}.scan";call("scan-export",archive,n,pol,scan)
    selected=test/f"direct-{role}.bin"
    selected.write_bytes(b"".join((altered/f"openings/{j}.bin").read_bytes() for j in selected_indices))
    for method,wire in [("select",selected),("scan",scan)]:
        # Role 1 contains the non-verifying packet; role 0 passes locally.
        report[f"{method}-bad-selected-role-{role}"]=call(method,public,keys,new_rec,new_cert,pol,
            test/"timely-native-refutation.history.json",wire,fails=(role==1))
        if role==0:
            assert report[f"{method}-bad-selected-role-{role}"]["state"]=="refuted"
# Catch duplicate positive evidence on the private client input as well.
dup=test/"private-duplicate.bin";dup.write_bytes(b"".join(good[j] for j in ids[1:])+good[ids[1]])
private=call("select",public,keys,rec,cert,test/"required-complete.policy.json",
             test/"early-partial.history.json",dup)
# The early history contains only a worker, so the duplicated coordinator row is still missing.
assert private["covered_required"]==len(ids)-1 and private["state"]=="pending"
report["private-duplicates"]=private
# An authentic but incomplete group opening cannot meet a stronger role policy.
for method in ["multi","leaf-scan"]:
    for name,roleset in [("worker",[1]),("empty",[]),("both",[0,1])]:
        pol=test/f"{name}.group-policy.json";put(pol,{"start":10,"window":10,"eager_roles":roleset})
        wire=test/f"{name}.{method}"
        call(method+"-export",src,n,32,pol,wire)
        decided=call(method,public,keys,rec,cert,pol,test/"required-withheld.history.json",wire)
        assert decided["execution_authorized"]
        report[f"{method}-{name}"]=decided
    quiet=test/"quiet.history.json";put(quiet,{"checkpoint_id":identities[honest],"registered_at":10,"tip":20,"events":[]})
    missing=call(method,public,keys,rec,cert,test/"both.group-policy.json",quiet,test/f"worker.{method}")
    assert missing["state"]=="pending"
    report[f"{method}-omitted-class"]=missing
    original_wire=(test/f"both.{method}").read_bytes()
    corruptions={"duplicate-index":original_wire[:8]+original_wire[4:8]+original_wire[12:],
                 "suffix":original_wire+b"X","truncated":original_wire[:-1]}
    for name,blob in corruptions.items():
        wire=test/f"{method}.{name}";wire.write_bytes(blob)
        report[f"{method}-{name}"]=call(method,public,keys,rec,cert,test/"both.group-policy.json",quiet,wire,fails=True)
    wire=test/f"changed.{method}"
    call(method+"-export",archive,n,32,test/"direct-0.policy.json",wire)
    result=call(method,public,keys,new_rec,new_cert,test/"direct-0.policy.json",
                test/"timely-native-refutation.history.json",wire)
    assert result["state"]=="refuted"
    report[f"{method}-optional-refutation"]=result
out=args.results/"controls.json"
put(out,{"cases":report,"native_invalid_index":i,"role":roles[i],"binary_sha256":hashlib.sha256(args.bin.read_bytes()).hexdigest()})
print(out)
