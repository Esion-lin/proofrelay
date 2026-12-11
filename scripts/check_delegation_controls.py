"""Controlled trust-boundary checks on archived local public evidence."""
from pathlib import Path
import json, os, shutil, subprocess, tempfile
R=Path(__file__).resolve().parents[1]
B=R/"target/release/proofrelay-converter-v15"
env=dict(os.environ,RAYON_NUM_THREADS="4")
name="tasks-8-balanced-rep-0"; c=R/"runs/benchmark"/name
r=R/"runs/role-finality-v1";rc=r/name; switched=r/"role-coverage-controls/changed"
issuer=R/"runs/large-agents"/name/"issuer-private"; rows={}
def test(label,accept,*args):
    p=subprocess.run([B,*map(str,args)],capture_output=True,text=True,env=env)
    assert (p.returncode==0)==accept,(label,p.stdout,p.stderr)
    result=json.loads(p.stdout) if accept else {"diagnostic":p.stderr.strip()}
    rows[label]={"accepted":accept,"result":result}
    return result
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp); f=d/"decision"; ns=d/"native"
    issue=["delegated-verdict","issue",c/"replay-receiver",22,32,16]
    verify=["delegated-verdict","verify",c/"receiver",22,32,16]
    ok=test("full-valid",True,*issue,c/"wire/compact.bin",issuer,f)
    test("full-signature",True,*verify,f)
    v=json.loads(f.read_bytes());v["view"]="00"*32;(d/"modified").write_text(json.dumps(v))
    test("full-modified-view",False,*verify,d/"modified")
    data=bytearray((c/"wire/compact.bin").read_bytes())
    data[-128:]=bytes.fromhex(json.loads((c/"archive/packets/event-0.json").read_bytes())["proof"])
    (d/"bad-wire").write_bytes(data)
    test("full-false-local",False,*issue,d/"bad-wire",issuer,d/"bad-endorsement")
    test("full-incomplete-wire",False,*issue,c/"wire/statements.bin",issuer,d/"short-endorsement")
    test("audit-original",True,"bridge-audit-record",c/"archive",22,R/"runs/benchmark/keys32",c/"record.json",ok["archive_root"])
    test("audit-unrelated-anchor",False,"bridge-audit-record",c/"archive",22,R/"runs/benchmark/keys32",c/"record.json","0")
    test("audit-changed-archive",False,"bridge-audit-record",switched/"archive",22,R/"runs/benchmark/keys32",c/"record.json",ok["archive_root"])
    test("native-valid",True,"packet-finality","attest-native",c/"archive",r/"keys32",rc/"record.json",issuer,ns)
    test("native-false",False,"packet-finality","attest-native",switched/"archive",r/"keys32",switched/"record.json",issuer,d/"invalid-native")
    check=["packet-finality","verify-native",c/"receiver",r/"keys32",rc/"record.json"]
    test("native-plus-source",True,*check,rc/"certificate",ns)
    test("native-foreign-source",False,*check,switched/"certificate",ns)
    (d/"wrong-domain").write_text(json.dumps(json.loads((rc/"record.json").read_bytes())["signature"]))
    test("capture-is-not-native",False,*check,rc/"certificate",d/"wrong-domain")
    test("native-substituted-root",False,"packet-finality","verify-native",c/"receiver",r/"keys32",
         switched/"record.json",switched/"certificate",ns)
    late=["bridge-verify-from-packets",c/"archive",22,R/"runs/benchmark/keys32",r/"keys32"]
    admitted=test("unsigned-projections",True,*late,rc/"record.json",c/"certificate")
    assert admitted["archive_root"]==ok["archive_root"] and not admitted["projection_signature_required"]
    assert admitted["certified_view_root"]==ok["view"] and admitted["source_or_packet_archive_read"]
    test("conflicting-genuine-checkpoint",False,*late,switched/"record.json",c/"certificate")
    test("changed-packets-under-original-checkpoint",False,"bridge-verify-from-packets",switched/"archive",22,
         R/"runs/benchmark/keys32",r/"keys32",rc/"record.json",c/"certificate")
    test("different-certified-trace",False,*late,rc/"record.json",R/"runs/benchmark/tasks-8-ladder-rep-1/certificate")
    assert not (d/"bad-endorsement").exists() and not (d/"invalid-native").exists()
(R/"results/delegation-controls-nov25.json").write_text(json.dumps(rows,indent=2))
print("verified",len(rows),"trust-boundary cases")
