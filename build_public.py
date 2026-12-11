"""Build current ProofRelay bridge and optional full-wrapper references."""
from pathlib import Path
import subprocess,os,argparse,tempfile,shutil
R=Path(__file__).resolve().parent;p=argparse.ArgumentParser();p.add_argument('--tests',action='store_true');p.add_argument('--references',action='store_true');p.add_argument('--cargo-home');p.add_argument('--cargo-target');p.add_argument('--go-mod-cache');p.add_argument('--go-cache');p.add_argument('--offline',action='store_true');a=p.parse_args();env=dict(os.environ,RAYON_NUM_THREADS='4',CARGO_BUILD_JOBS='2')
for arg,key in [(a.cargo_home,'CARGO_HOME'),(a.cargo_target,'CARGO_TARGET_DIR'),(a.go_mod_cache,'GOMODCACHE'),(a.go_cache,'GOCACHE')]:
 if arg:env[key]=str(Path(arg).resolve())
(R/'bin').mkdir(exist_ok=True);common=['--manifest-path',str(R/'Cargo.toml'),'--locked','--release','--features','envelope','--bin','proofrelay-converter-v15']+(['--offline'] if a.offline else [])
subprocess.run(['cargo','build',*common],env=env,cwd=tempfile.gettempdir(),check=True)
if a.tests:subprocess.run(['cargo','test',*common],env=env,cwd=tempfile.gettempdir(),check=True)
target=Path(env.get('CARGO_TARGET_DIR',str(R/'target')));shutil.copy2(target/'release/proofrelay-converter-v15',R/'bin/bridge-envelope')
if a.references:
 subprocess.run(['go','-C',str(R/'reference-seal'),'build','-o',str(R/'bin/proofrelay-view-seal'),'.'],env=env,cwd=tempfile.gettempdir(),check=True)
 if a.tests:subprocess.run(['go','-C',str(R/'reference-seal'),'test','-count=1','.'],env=env,cwd=tempfile.gettempdir(),check=True)
print('Built source; run reproduce_public.py. Received proofs remain checked.')
