"""Archive-root-only verification, delegated verdict and native+source on public evidence."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

V = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--binary", type=Path, default=V/"target/release/proofrelay-converter-v15")
args = parser.parse_args()
folder = V/"fixtures/deployment-review-v1"
role = V/"fixtures/role-finality-v1"
receiver = role/"receiver"
good = role/"good"
env = dict(os.environ, RAYON_NUM_THREADS="4")

def verify(*argv):
    return json.loads(subprocess.check_output([args.binary,*map(str,argv)],env=env))

with tempfile.TemporaryDirectory() as tmp:
    origin=Path(tmp)/"origin"
    shutil.copytree(receiver,origin)
    shutil.copytree(folder/"packets",origin/"packets")
    command=["bridge-verify-from-packets",origin,22,folder/"keys",role/"keys"]
    audited=verify(*command,good/"record.json",folder/"aggregate-certificate")
    full=verify("delegated-verdict","verify",receiver,22,32,16,folder/"decision.json")
    native=verify("packet-finality","verify-native",receiver,role/"keys",good/"record.json",
                  good/"certificate",folder/"native.json")
    assert audited["private_computation_authorized"] and not audited["projection_signature_required"]
    assert full["execution_authorized"] and native["execution_authorized"]
    assert full["archive_root"]==audited["archive_root"]
    assert int(full["view"])==int(audited["certified_view_root"])==int.from_bytes(bytes.fromhex(native["view"]),"little")
    wrong=subprocess.run([args.binary,*map(str,command),role/"bad/record.json",folder/"aggregate-certificate"],
                         capture_output=True,text=True,env=env)
    assert wrong.returncode and "independent packet checkpoint does not open" in wrong.stderr
    print(json.dumps({"events":22,"verified_same_view":True,"projection_signature_present":False,
                      "foreign_authenticated_checkpoint_refused":True,"private_keys_used":False},indent=2))
