"""Verify retained public artifacts; never opens issuing/owner secrets."""
from pathlib import Path
import subprocess,os,json,argparse,tempfile,shutil
R=Path(__file__).resolve().parent;p=argparse.ArgumentParser();p.add_argument('--binary',type=Path,default=R/'bin/bridge-envelope');p.add_argument('--references',action='store_true');p.add_argument('--regenerate-source',action='store_true');a=p.parse_args();E=dict(os.environ,RAYON_NUM_THREADS='4');B=a.binary.resolve();results=[]
def call(args,ok=True):
 p=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=E)
 if (p.returncode==0)!=ok:raise RuntimeError(str(args)+p.stdout+p.stderr)
 return [json.loads(x) for x in p.stdout.splitlines() if x.startswith('{')][-1] if ok else {'rejected':True,'reason':p.stderr.strip()}
index=json.loads((R/'public/index.json').read_text())
for c in index['cases']:
 d=R/'public/cases'/c['case'];n=c['events'];keys=R/'public/keys'/str(c['capacity'])
 v=call([B,'bridge-verify',d/'receiver',n,keys,d/'record.json',d/'certificate'])
 for mode,wire in [('compact','compact.bin'),('aggregate','statements.bin')]:
  args=[B,'bridge-baseline-'+mode,d/'replay-receiver',n,keys,d/'record.json',d/'wire'/wire]
  if mode=='aggregate':args+=[d/'certificate/aggregate.bin']
  z=call(args);assert (v['archive_root'],v['certified_view_root'])==(z['archive_root'],z['certified_view_root'])
 results.append({'case':c['case'],'same_complete_outputs':True})
control=R/'public/control';keys=R/'public/keys/4'
call([B,'bridge-verify',control/'receiver',4,keys,control/'record.json',control/'certificate'])
call([B,'bridge-verify',control/'receiver',4,keys,control/'false-record.json',control/'false-certificate'],False)
with tempfile.TemporaryDirectory(prefix='proofrelay-v25-') as tmp:
 t=Path(tmp);v=call([B,'bridge-forged-vector-control',control/'false-archive',4,keys,control/'false-record.json',t/'fake.bin']);assert v['false_original_equations']==2
 if a.regenerate_source:
  new=t/'new-source-keys';call([B,'bridge-source-keygen',control/'archive',4,keys,new]);call([B,'bridge-prove',control/'archive',4,new,t/'fresh-certificate']);fresh=call([B,'bridge-verify',control/'receiver',4,new,control/'record.json',t/'fresh-certificate']);assert fresh['private_computation_authorized']
if a.references:
 seal=R/'bin/proofrelay-view-seal';ref=R/'public/references'
 for method,cmd in [('full_batch','anchor-execution-verify'),('exact','anchor-exact-execution-verify')]:
  for i in range(3):call([B,cmd,control/'receiver',4,4,ref/(method+'-record.json'),ref/(method+'-keys'),ref/f'{method}-{i}.bin',seal])
out={'status':'pass','workflows_checked':len(results),'matched_baselines_checked':2*len(results),'original_false_equation_control':True,'offline_source_regeneration':a.regenerate_source,'reference_proofs_checked':6 if a.references else 0,'results':results};print(json.dumps(out,indent=2))
