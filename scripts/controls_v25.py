from pathlib import Path
import json,shutil,subprocess,os,hashlib
R=Path(__file__).resolve().parents[1];P=R.parent;B=R/'bin/bridge-controls';E=dict(os.environ,RAYON_NUM_THREADS='4');D=R/'runs/controls';D.mkdir(exist_ok=False);results=[]
def run(args,label,accept=True):
 p=subprocess.run(list(map(str,args)),capture_output=True,text=True,env=E);(R/'results'/('control-'+label+'.log')).write_text(p.stdout+'\n'+p.stderr)
 if (p.returncode==0)!=accept:raise RuntimeError(label+' unexpected exit: '+p.stdout+p.stderr)
 v={'case':label,'expected_accept':accept,'observed_accept':p.returncode==0,'stderr':p.stderr[-600:]}
 if accept:v['result']=[json.loads(l) for l in p.stdout.splitlines() if l.startswith('{')][-1]
 results.append(v);return v.get('result')
a=D/'archive';shutil.copytree(P/'resident-prover-v24-2026-11-21/runs/cases/a/archive',a);k=D/'keys';c=D/'certificate';r=D/'record.json';recv=D/'receiver'
run([B,'bridge-setup',a,4,4,16,k],'setup')
run([B,'bridge-prove',a,4,k,c],'prove-before-signature');assert not r.exists()
issuer=P/'source-bound-v21-2026-11-16/runs/grounded-agents/workers-2-rep-1/issuer-private'
run([B,'bridge-capture',a,4,k,issuer,r],'record-after-proof')
shutil.copytree(P/'resident-prover-v24-2026-11-21/runs/cases/a/receiver',recv)
run([B,'bridge-verify',recv,4,k,r,c],'archive-free-verifier')
run([B,'bridge-cancel-control',a,4,k,r,D/'cancelled-vector'],'cancellation-necessity')
# The same original record and certified source inputs accept the unbound
# aggregate verifier, yet the production verifier rejects the changed vector.
x=D/'cancel-cert';shutil.copytree(c,x);shutil.copy2(D/'cancelled-vector/cancelling-aggregate.bin',x/'aggregate.bin')
run([B,'bridge-verify',recv,4,k,r,x],'reject-unpinned-aggregate',False)
# Truthful attestation of that false vector does not restore execution authority.
y=D/'false-certificate';false_record=D/'false-record.json';run([B,'bridge-prove',D/'cancelled-vector',4,k,y],'false-local-source-proof')
run([B,'bridge-capture',D/'cancelled-vector',4,k,issuer,false_record],'truthful-false-local-record')
run([B,'bridge-verify',recv,4,k,false_record,y],'reject-truthful-invalid-local',False)
run([B,'bridge-forged-vector-control',D/'cancelled-vector',4,k,false_record,D/'fabricated-vector.bin'],'false-original-equations-necessity')
cc=D/'fabricated-certificate';shutil.copytree(y,cc);shutil.copy2(D/'fabricated-vector.bin',cc/'aggregate.bin');run([B,'bridge-verify',recv,4,k,false_record,cc],'reject-fabricated-vector',False)
for field in ['challenge','statement_root','archive_root','context_digest']:
 rr=D/(field+'.json');z=json.loads(r.read_text());z['body'][field]=str(int(z['body'][field])+1);rr.write_text(json.dumps(z));run([B,'bridge-verify',recv,4,k,rr,c],'changed-record-'+field,False)
for field in ['sums','view_root']:
 cc=D/('changed-'+field);shutil.copytree(c,cc);z=json.loads((cc/'outputs.json').read_text());
 if field=='sums':z[field][0]=str(int(z[field][0])+1)
 else:z[field]=str(int(z[field])+1)
 (cc/'outputs.json').write_text(json.dumps(z));run([B,'bridge-verify',recv,4,k,r,cc],'changed-output-'+field,False)
for filename in ['source.bin','aggregate.bin']:
 for mode in ['suffix','truncation']:
  cc=D/(filename+'-'+mode);shutil.copytree(c,cc);raw=(cc/filename).read_bytes();(cc/filename).write_bytes(raw+b'\0' if mode=='suffix' else raw[:-1]);run([B,'bridge-verify',recv,4,k,r,cc],filename+'-'+mode,False)
rr=D/'unknown-record.json';z=json.loads(r.read_text());z['body']['untrusted']=True;rr.write_text(json.dumps(z));run([B,'bridge-verify',recv,4,k,rr,c],'unknown-record-field',False)
cc=D/'unknown-output';shutil.copytree(c,cc);z=json.loads((cc/'outputs.json').read_text());z['untrusted']=True;(cc/'outputs.json').write_text(json.dumps(z));run([B,'bridge-verify',recv,4,k,r,cc],'unknown-output-field',False)
rr=D/'duplicate-record.json';rr.write_text(r.read_text().replace('"body": {','"body": {}, "body": {',1));assert rr.read_bytes()!=r.read_bytes();run([B,'bridge-verify',recv,4,k,rr,c],'duplicate-json-field',False)
run([B,'bridge-verify',recv,3,k,r,c],'wrong-event-count',False)
# Whole source proof substitution from a separately authorized new workflow.
foreign=R/'runs/benchmark/tasks-8-balanced-rep-0/certificate';cc=D/'foreign-source';shutil.copytree(c,cc);shutil.copy2(foreign/'source.bin',cc/'source.bin');run([B,'bridge-verify',recv,4,k,r,cc],'cross-workflow-source-proof',False)
(R/'results/controls-v25.json').write_text(json.dumps({'status':'pass','checks':results,'rejection_controls':sum(not x['expected_accept'] for x in results),'necessity_control_executed':True,'private_witnesses_for_conversion':False},indent=2));print('All bridge controls passed.',flush=True)
