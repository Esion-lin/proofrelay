"""Offline matched-client experiment; launch only after population completion.
Every proof precedes its record signature. Per-workflow medians have 15 clients;
3 different workload runs per task count are NOT treated as timing repetitions.
"""
from pathlib import Path
import os,json,subprocess,shutil,time,statistics,hashlib,sys
R=Path(__file__).resolve().parents[1];P=R.parent;B=R/'bin/bridge-envelope';E=dict(os.environ,RAYON_NUM_THREADS='4')
assert (R/'results/large-agents-v25.json').exists(),'wait for model population to finish'
assert json.loads((R/'results/large-agents-v25.json').read_text())['status']=='pass'
out=R/'runs/benchmark';out.mkdir(exist_ok=False)
plan={'timing':'offline after collection, sequential processes, four Rayon threads','client_repetitions':15,'source_proofs_per_workflow':1,'cases':12,'cross_workflow_distributions_not_timing_replicates':True,'proving_parameter_format':'digest-pinned uncompressed; received certificates checked','binary_sha256':hashlib.sha256(B.read_bytes()).hexdigest()}
(R/'results/benchmark-plan-v25.json').write_text(json.dumps(plan,indent=2))
def run(args,label):
 t=time.perf_counter();p=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=E);(R/'results'/(label+'.log')).write_text(p.stdout+'\n'+p.stderr)
 if p.returncode:raise RuntimeError(label+': '+p.stderr[-2000:])
 vals=[json.loads(l) for l in p.stdout.splitlines() if l.startswith('{')]
 v=vals[-1] if vals else {'status':'pass'};v['process_wall_ms']=(time.perf_counter()-t)*1000;return v
cases=json.loads((R/'results/large-agents-v25.json').read_text())['cases'];rows=[];setups=[]
for idx,c in enumerate(cases):
 name=c['case'];tasks=c['leaves'];n=len(c['events']);cap=1<<(n-1).bit_length();program=2*tasks;keys=out/f'keys{cap}';original=R/'runs/large-agents'/name
 d=out/name;d.mkdir();archive=d/'archive';shutil.copytree(original/'bundle',archive)
 shutil.copy2(original/'source-approval-descriptor.json',archive/'source-approval-descriptor.json')
 run([B,'cache-source',archive],f'approve-cache-{name}')
 if not keys.exists():setups.append(run([B,'bridge-setup',archive,n,cap,program,keys],f'setup-cap{cap}'));(R/'results/setups-v25.json').write_text(json.dumps(setups,indent=2))
 construction=run([B,'bridge-prove',archive,n,keys,d/'certificate'],f'prove-{name}')
 recording=run([B,'bridge-capture',archive,n,keys,original/'issuer-private',d/'record.json'],f'record-{name}')
 assert json.loads((d/'certificate/unsigned-record.json').read_text())==json.loads((d/'record.json').read_text())['body']
 export=run([B,'bridge-baseline-export',archive,n,d/'wire'],f'wire-{name}')
 recv=d/'receiver';(recv/'params').mkdir(parents=True)
 for f in ['expected.json','policy.json','seals.json']:shutil.copy2(archive/f,recv/f)
 shutil.copy2(archive/'params/local.vk',recv/'params/local.vk')
 replay=d/'replay-receiver';shutil.copytree(recv,replay)
 for f in ['approved-source.json',f'expected-{n}.json']:shutil.copy2(archive/f,replay/f)
 shutil.copy2(archive/'params/program.json',replay/'params/program.json')
 methods={'bridge':[B,'bridge-verify',recv,n,keys,d/'record.json',d/'certificate'],
 'compact':[B,'bridge-baseline-compact',replay,n,keys,d/'record.json',d/'wire/compact.bin'],
 'aggregate_replay':[B,'bridge-baseline-aggregate',replay,n,keys,d/'record.json',d/'wire/statements.bin',d/'certificate/aggregate.bin']}
 measurements={k:[] for k in methods}
 for rep in range(15):
  order=list(methods);order=order[rep%3:]+order[:rep%3]
  for k in order:measurements[k].append(run(methods[k],f'client-{name}-{rep}-{k}'))
 roots={(v['archive_root'],v['certified_view_root']) for samples in measurements.values() for v in samples};assert len(roots)==1
 z={'case':name,'tasks':tasks,'topology':c['topology'],'retry':any(x['controlled_gateway_failure'] for x in c['model_call_records']),'events':n,'capacity':cap,'program_capacity':program,'construction':construction,'recording':recording,'wire_export':export,'clients':measurements,'medians':{k:statistics.median(v['total_verify_ms'] for v in samples) for k,samples in measurements.items()},'traffic':{k:samples[0]['certificate_bytes'] for k,samples in measurements.items()},'matching_outputs':True,'archive_free_bridge_receiver':True,'proof_before_record':True}
 rows.append(z);(R/'results/benchmark-partial-v25.json').write_text(json.dumps(rows,indent=2));print(name,'prove_s',round(construction['total_prove_ms']/1000,2),'verify_ms',z['medians'],flush=True)
(R/'results/benchmark-v25.json').write_text(json.dumps({'status':'pass','plan':plan,'cases':rows,'setups':setups},indent=2))
