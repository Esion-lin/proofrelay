from pathlib import Path
import subprocess,resource,json,os,sys
R=Path(__file__).resolve().parents[1];D=R/'runs/resource';D.mkdir(exist_ok=False);B=R/'bin/bridge-envelope';data=[]
# Each high-water mark is sampled in a fresh parent process, not inherited maxima.
for tasks,cap in [(8,32),(64,256)]:
 case=f'tasks-{tasks}-balanced-rep-0';base=R/'runs/benchmark'/case;n=3*tasks-2;cmd=[str(B),'bridge-prove',str(base/'archive'),str(n),str(R/f'runs/benchmark/keys{cap}'),str(D/case)]
 helper='import subprocess,resource,json,sys,os;p=subprocess.run(sys.argv[1:],capture_output=True,text=True,env=dict(os.environ,RAYON_NUM_THREADS="4"));print(json.dumps({"exit_code":p.returncode,"maxrss_bytes":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,"stdout":p.stdout,"stderr":p.stderr}))'
 p=subprocess.run([sys.executable,'-c',helper,*cmd],capture_output=True,text=True,check=True);v=json.loads(p.stdout);assert v['exit_code']==0,v;v.update(tasks=tasks,capacity=cap,events=n,metric='Darwin child peak RSS; not minimum required RAM');data.append(v)
(R/'results/resources-v25.json').write_text(json.dumps({'status':'pass','probes':data},indent=2))
