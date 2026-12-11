"""Fresh same-archive cold comparison with both full verifier wrappers.
Each construction includes key and witness loading, proving, and self verification.
Independent research setups, same native packets/source/view, same four threads.
"""
from pathlib import Path
import subprocess,os,json,time,statistics
R=Path(__file__).resolve().parents[1];P=R.parent;D=R/'runs/small-reference';D.mkdir(exist_ok=False);B=R/'bin/bridge-envelope';G=P/'resident-prover-v24-2026-11-21/bin/proofrelay-view-seal';A=P/'resident-prover-v24-2026-11-21/runs/cases/a';E=dict(os.environ,RAYON_NUM_THREADS='4',GOMAXPROCS='4');rows=[]
def run(args,label):
 t=time.perf_counter();p=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=E);(R/'results'/('small-'+label+'.log')).write_text(p.stdout+'\n'+p.stderr)
 if p.returncode:raise RuntimeError(label+p.stderr[-1000:])
 v=[json.loads(x) for x in p.stdout.splitlines() if x.startswith('{')][-1];v['process_wall_ms']=(time.perf_counter()-t)*1000;return v
keys=R/'runs/controls/keys';record=R/'runs/controls/record.json'
methods={'bridge':None,'full_batch':(P/'full-transcript-v23-2026-11-18/runs/keys4',A/'export/assignment.json',P/'resident-prover-v24-2026-11-21/bin/anchor-envelope',A/'record.json'),'exact':(P/'archive-bound-v22-2026-11-17/runs/direct-view-keys4',A/'direct-assignment.json',P/'archive-bound-v22-2026-11-17/bin/anchor-envelope',A/'direct-record.json')}
for rep in range(3):
 order=list(methods);order=order[rep:]+order[:rep]
 for method in order:
  dest=D/f'{method}-{rep}'
  if method=='bridge':
   z=run([B,'bridge-prove',A/'archive',4,keys,dest],f'{method}-{rep}');v=run([B,'bridge-verify',A/'receiver',4,keys,record,dest],f'verify-{method}-{rep}');t=z['total_prove_ms']
  else:
   key,assignment,client,rec=methods[method];z=run([G,'prove',key,assignment,dest.with_suffix('.bin')],f'{method}-{rep}');v=run([client,'anchor-execution-verify',A/'receiver',4,4,rec,key,dest.with_suffix('.bin'),G],f'verify-{method}-{rep}');t=z['total_ms'];v['archive_root']=json.loads(rec.read_text())['archive_root'];v['archive_root_from_verified_record']=True
  rows.append({'method':method,'replicate':rep,'construction':z,'complete_verify':v,'construction_ms':t});(R/'results/small-reference-partial-v25.json').write_text(json.dumps(rows,indent=2));print(method,rep,round(t/1000,3),flush=True)
assert len({(x['complete_verify']['archive_root'],x['complete_verify']['certified_view_root']) for x in rows})==1
(R/'results/small-reference-v25.json').write_text(json.dumps({'status':'pass','cases':rows,'matched_source_archive_view':True,'medians_ms':{m:statistics.median(x['construction_ms'] for x in rows if x['method']==m) for m in methods}},indent=2))
