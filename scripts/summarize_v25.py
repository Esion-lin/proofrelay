from pathlib import Path
import json,statistics,csv
R=Path(__file__).resolve().parents[1]
b=json.loads((R/'results/benchmark-v25.json').read_text());p=json.loads((R/'results/large-agents-v25.json').read_text());rows=[]
for n in [8,16,32,64]:
 cs=[x for x in b['cases'] if x['tasks']==n];assert len(cs)==3
 s={'tasks':n,'events_min':min(c['events'] for c in cs),'events_max':max(c['events'] for c in cs),'capacity':cs[0]['capacity'],'program_capacity':cs[0]['program_capacity']}
 for k in ['bridge','compact','aggregate_replay']:
  s[k+'_ms']=statistics.median(c['medians'][k] for c in cs);s[k+'_min_ms']=min(c['medians'][k] for c in cs);s[k+'_max_ms']=max(c['medians'][k] for c in cs);s[k+'_bytes']=statistics.median(c['traffic'][k] for c in cs)
 for key in ['total_prove_ms','source_prove_ms','key_load_ms','aggregate_ms','synthesis_and_record_views_ms']:s[key]=statistics.median(c['construction'][key] for c in cs)
 s['record_ms']=statistics.median(c['recording']['record_ms'] for c in cs);s['constraints']=next(x['constraints'] for x in b['setups'] if x['capacity']==s['capacity']);s['pk_bytes']=next(x['source_pk_bytes'] for x in b['setups'] if x['capacity']==s['capacity']);s['aggregate_bytes']=cs[0]['construction']['aggregate_bytes'];s['compact_speedup']=s['compact_ms']/s['bridge_ms'];s['aggregate_speedup']=s['aggregate_replay_ms']/s['bridge_ms'];s['break_even_checks']=None if s['aggregate_replay_ms']<=s['bridge_ms'] else (s['total_prove_ms']-s['aggregate_ms'])/(s['aggregate_replay_ms']-s['bridge_ms']);rows.append(s)
records=[r for c in p['cases'] for r in c['model_call_records']];valid=[r for r in records if not r['controlled_gateway_failure']]
out={'status':'pass','population':{'workflows':len(p['cases']),'model_calls':p['actual_model_calls'],'local_proofs':p['new_local_proofs'],'accepted_task_observations':len(valid),'correct_task_observations':sum(r['semantic_correct'] for r in valid),'incorrect_task_observations':sum(not r['semantic_correct'] for r in valid),'controlled_gateway_failures':len(records)-len(valid),'reference_final_equal':sum(c['final_value']==c['reference_total'] for c in p['cases']),'worker_identities':8,'coordinator_identities':1},'scales':rows,'method':'median of three per-workflow client medians; each client median has 15 timing repetitions; workloads not pooled into independent timing samples'}
(R/'results/summary-v25.json').write_text(json.dumps(out,indent=2))
with (R/'results/scaling-v25.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
print(json.dumps(out,indent=2))
