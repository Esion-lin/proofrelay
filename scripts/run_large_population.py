from pathlib import Path
import sys,subprocess,json,urllib.request,hashlib,time
R=Path(__file__).resolve().parents[1];d=R/'runs/large-agents';d.mkdir(parents=True, exist_ok=False)
models=json.load(urllib.request.urlopen('http://127.0.0.1:11434/api/tags',timeout=10));selected=[x for x in models['models'] if x['name']=='qwen3.5:9b'];assert len(selected)==1
(R/'results/model-v25.json').write_text(json.dumps(selected[0],indent=2));cases=[]
plan=[{'tasks':n,'replicate':rep,'topology':'ladder' if rep==1 else 'balanced','retry':rep==2} for n in [8,16,32,64] for rep in range(3)]
(R/'results/population-plan-v25.json').write_text(json.dumps({'status':'planned_before_execution','cases':plan,'registered_worker_agents':8,'coordinator_agents':1,'source':'synthetic grounded business records; genuine local model calls; not an external benchmark','frozen_calls_reused':0,'script_sha256':hashlib.sha256((R/'scripts/run_grounded_agents.py').read_bytes()).hexdigest()},indent=2))
for c in plan:
 name=f"tasks-{c['tasks']}-{c['topology']}-rep-{c['replicate']}";out=d/name;cmd=[sys.executable,str(R/'scripts/run_grounded_agents.py'),'--binary',str(R/'bin/bridge-envelope'),'--output',str(out),'--leaves',str(c['tasks']),'--replicate',str(c['replicate']),'--topology',c['topology']]
 if c['retry']:cmd+=['--retry']
 with (d/(name+'.log')).open('w') as log:p=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT)
 if p.returncode:raise RuntimeError('workflow failed: '+name)
 v=json.loads((out/'execution.json').read_text());v['case']=name;cases.append(v);(R/'results/large-agents-partial-v25.json').write_text(json.dumps(cases,indent=2));print(name,'calls',v['actual_model_calls'],'events',len(v['events']),flush=True)
(R/'results/large-agents-v25.json').write_text(json.dumps({'status':'pass','cases':cases,'model':selected[0],'actual_model_calls':sum(x['actual_model_calls'] for x in cases),'new_local_proofs':sum(len(x['events']) for x in cases),'complete_workflows':len(cases),'frozen_model_calls_reused':0,'external_model_calls':0},indent=2));print('Complete large real-agent population.',flush=True)
