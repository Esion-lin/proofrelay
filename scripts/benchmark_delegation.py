"""Replay alternative trust grants, then measure fresh process CPU and elapsed crossovers."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import statistics as stats
import subprocess
import tempfile
import time

R=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument("output",type=Path)
parser.add_argument("--phase",choices=["roles","cost"],required=True)
args=parser.parse_args()
D=args.output.resolve()
D.mkdir(parents=True,exist_ok=False)
B=R/"target/release/proofrelay-converter-v15"
ENV=dict(os.environ,RAYON_NUM_THREADS="4")
POP=json.loads((R/"results/benchmark-v25.json").read_bytes())["cases"]
RUN=R/"runs/benchmark"
ROLE=R/"runs/role-finality-v1"
rows=[]

def save():
    (D/"observations.json").write_text(json.dumps({"phase":args.phase,"threads":4,"binary_sha256":hashlib.sha256(B.read_bytes()).hexdigest(),
        "primary_source":"12 archived v25 executions","timing":"whole child process, wait4 CPU=user+system, monotonic elapsed",
        "cases":rows},indent=2))

def invoke(*args,bad=False):
    with tempfile.TemporaryFile() as out:
        then=time.monotonic()
        proc=subprocess.Popen([B,*map(str,args)],env=ENV,stdout=out,stderr=subprocess.STDOUT)
        _,status,ru=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(status)
        elapsed=(time.monotonic()-then)*1000
        out.seek(0); data=out.read().decode(errors="replace")
    if bad:
        assert proc.returncode!=0, args[0]
        return {"expected_rejection":True,"reason":data[-250:]}
    if proc.returncode:raise RuntimeError(f"{args[0]}: {data[-1200:]}")
    return dict(json.loads(data.strip().splitlines()[-1]),elapsed_process_ms=elapsed,
                cpu_process_ms=1000*(ru.ru_utime+ru.ru_stime),peak_rss_bytes=ru.ru_maxrss)

for original in POP:
    name=original["case"]; n=original["events"]; cap=original["capacity"]; p=original["program_capacity"]
    if args.phase=="cost" and cap!=256:continue
    a=RUN/name; role=ROLE/name; work=D/name; work.mkdir()
    archive,recv,rr=a/"archive",a/"receiver",a/"replay-receiver"
    key,rolekey=RUN/f"keys{cap}",ROLE/f"keys{cap}"
    issuer=R/"runs/large-agents"/name/"issuer-private"
    row={"case":name,"events":n,"capacity":cap}
    if args.phase=="roles":
        full,native=work/"decision.json",work/"native.json"
        row["issue_full"]=invoke("delegated-verdict","issue",rr,n,cap,p,a/"wire/compact.bin",issuer,full)
        assert row["issue_full"]["archive_root"]==original["clients"]["bridge"][0]["archive_root"]
        assert row["issue_full"]["view"]==original["clients"]["bridge"][0]["certified_view_root"]
        row["issue_native"]=invoke("packet-finality","attest-native",archive,rolekey,role/"record.json",issuer,native)
        row["audit"]=invoke("bridge-audit-record",archive,n,key,a/"record.json",row["issue_full"]["archive_root"])
        row["native_total_bytes"]=sum((role/"certificate"/f).stat().st_size for f in ("source.bin","view.bin","counts.bin"))+(role/"record.json").stat().st_size+native.stat().st_size
        row["full_bytes"]=full.stat().st_size
        cmds={"full":["delegated-verdict","verify",recv,n,cap,p,full],
              "native":["packet-finality","verify-native",recv,rolekey,role/"record.json",role/"certificate",native]}
        row["checks"]={k:[] for k in cmds}
        for j in range(6):
            order=list(cmds) if j%2==0 else list(reversed(cmds))
            for k in order:
                check=invoke(*cmds[k]); assert check["execution_authorized"]
                if k=="full": assert check["view"]==row["issue_full"]["view"]
                else: assert int.from_bytes(bytes.fromhex(check["view"]),"little")==int(row["issue_full"]["view"])
                row["checks"][k].append(check)
    else:
        row["prepare_bridge"]=invoke("bridge-prove",archive,n,key,work/"certificate")
        row["prepare_aggregate"]=invoke("bridge-aggregate-only",archive,n,key,a/"record.json",work/"aggregate.bin")
        cmds={"bridge":["bridge-verify",recv,n,key,a/"record.json",work/"certificate"],
              "compact":["bridge-baseline-compact",rr,n,key,a/"record.json",a/"wire/compact.bin"],
              "aggregate":["bridge-baseline-aggregate",rr,n,key,a/"record.json",a/"wire/statements.bin",work/"aggregate.bin"]}
        row["checks"]={k:[] for k in cmds}
        for j in range(6):
            order=list(cmds);order=order[j%3:]+order[:j%3]
            for k in order:
                check=invoke(*cmds[k]);assert check["archive_root"]==original["clients"]["bridge"][0]["archive_root"]
                assert check["certified_view_root"]==original["clients"]["bridge"][0]["certified_view_root"]
                row["checks"][k].append(check)
        row["break_even"]={}
        for metric in ["cpu_process_ms","elapsed_process_ms"]:
            checks={k:stats.median(i[metric] for i in v) for k,v in row["checks"].items()}
            row["break_even"][metric]={}
            for ref in ("compact","aggregate"):
                delta=checks[ref]-checks["bridge"]
                prep=row["prepare_bridge"][metric]-(row["prepare_aggregate"][metric] if ref=="aggregate" else 0)
                row["break_even"][metric][ref]=math.ceil(prep/delta) if delta>0 else None
    rows.append(row);save();print(name,flush=True)
