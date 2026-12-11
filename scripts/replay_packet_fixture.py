"""Replay public decisions without an archive, source proving key or issuer."""
import argparse
import json
from pathlib import Path
import subprocess

root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument("--bin",type=Path,default=root/"target/release/proofrelay-converter-v15")
args=parser.parse_args()
f=root/"fixtures/role-finality-v1"
def check(op,case,*inputs):
    p=f/case
    result=subprocess.run([args.bin,"packet-finality",op,f/"receiver",f/"keys",p/"record.json",
        *([] if op=="judge" else [p/"certificate"]),*[p/i for i in inputs]],check=True,text=True,capture_output=True)
    return json.loads(result.stdout)
def state(expected,op,case,*inputs):
    actual=check(op,case,*inputs)["state"]
    assert actual==expected,(actual,expected)
    print(case,op,expected)
for method in ("multi","leaf-scan"):
    state("final-monitored",method,"good","worker.policy.json","quiet.json","worker."+method)
state("pending","multi","good","both.policy.json","quiet.json","worker.multi")
state("source-only","check","bad")
assert not check("judge","bad","failing-slot.bin")["native_valid"]
state("refuted","board","bad","no-mandatory.policy.json","challenge.json")
state("pending","board","bad","worker.policy.json","quiet.json")
state("final-monitored","board","bad","no-mandatory.policy.json","quiet.json")
