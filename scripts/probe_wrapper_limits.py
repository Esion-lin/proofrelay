"""Bounded four-thread resource probes on Darwin. A guard stop is not an OS OOM."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

V = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("work", type=Path)
parser.add_argument("--bridge-only", action="store_true")
parser.add_argument("--setup-first", action="store_true", help="time the normal key setup, which compiles its own circuit")
parser.add_argument("--rss-gib", type=int, default=12)
parser.add_argument("--wall-seconds", type=int, default=120)
parser.add_argument("--bridge-capacity", choices=[256,512],type=int,default=512)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, RAYON_NUM_THREADS="4", GOMAXPROCS="4")
rust = V/"bin/bridge-envelope"
go = V/"output/proofrelay-v25/bin/proofrelay-view-seal"
archive = V/"runs/benchmark/tasks-8-balanced-rep-0/archive"
rss_limit, seconds = args.rss_gib*1024**3, args.wall_seconds
rows = []
procinfo = ctypes.CDLL("/usr/lib/libproc.dylib")

def save():
    (work/"observations.json").write_text(json.dumps({"profile":"Darwin child RSS, sampled 100 ms, wait4 high water bytes",
        "rss_guard_bytes":rss_limit,"wall_guard_per_stage_s":seconds,"threads":4,"rows":rows,
        "executables":{x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in (rust,go)}},indent=2))

def stage(name,cmd):
    start=time.monotonic(); stop=None; misses=0
    with (work/(name+".log")).open("w") as log:
        child=subprocess.Popen(list(map(str,cmd)),stdout=log,stderr=subprocess.STDOUT,env=env)
        try:
            while True:
                pid,status,usage=os.wait4(child.pid,os.WNOHANG)
                if pid:
                    child.returncode=os.waitstatus_to_exitcode(status);break
                buffer=ctypes.create_string_buffer(128)
                if procinfo.proc_pidinfo(child.pid,4,0,buffer,96)!=96:
                    misses+=1
                    if misses==10 and stop is None:
                        stop="monitor-unavailable"; child.kill()
                    time.sleep(.05); continue
                misses=0
                rss=int.from_bytes(buffer.raw[8:16],"little")
                if stop is None and (rss>rss_limit or time.monotonic()-start>seconds):
                    stop="rss-guard" if rss>rss_limit else "wall-guard"
                    child.kill()
                time.sleep(.1)
        finally:
            if child.returncode is None: child.kill(); child.wait()
    log=(work/(name+".log")).read_text(errors="replace")
    summaries=[json.loads(l) for l in log.splitlines() if l.startswith("{") and l.endswith("}")]
    row={"stage":name,"exit":child.returncode,"outcome":stop or ("pass" if child.returncode==0 else "error"),
         "elapsed_s":time.monotonic()-start,"peak_rss_bytes":usage.ru_maxrss,"user_s":usage.ru_utime,
         "sys_s":usage.ru_stime,"result":summaries[-1] if summaries else None}
    rows.append(row);save();print(name,row["outcome"],round(row["elapsed_s"],2),flush=True)
    return row["outcome"]=="pass"

save()
if args.bridge_only:
    archive=V/"runs/benchmark/tasks-64-balanced-rep-0/archive"
    cap = args.bridge_capacity
    key = work / f"keys{cap}"
    if stage(f"bridge-{cap}-setup",[rust,"bridge-setup",archive,190,cap,128,key]):
        if stage(f"bridge-{cap}-prove",[rust,"bridge-prove",archive,190,key,work/"certificate"]):
            issuer=V/"runs/large-agents/tasks-64-balanced-rep-0/issuer-private"
            receiver=V/"runs/benchmark/tasks-64-balanced-rep-0/receiver"
            if stage(f"bridge-{cap}-capture",[rust,"bridge-capture",archive,190,key,issuer,work/"record.json"]):
                stage(f"bridge-{cap}-verify",[rust,"bridge-verify",receiver,190,key,work/"record.json",work/"certificate"])
else:
    for mode,export in [("batch","anchor-export"),("exact","anchor-exact-export")]:
        shape=work/(mode+"-export")
        if not stage(mode+"-export",[rust,export,archive,22,32,16,shape]):
            continue
        if not args.setup_first and not stage(mode+"-compile",[go,"compile",shape/"shape.json",work/(mode+"-compile")]):
            continue
        keys=work/(mode+"-keys")
        if stage(mode+"-setup",[go,"setup",shape/"shape.json",keys]):
            stage(mode+"-prove",[go,"prove",keys,shape/"assignment.json",work/(mode+".bin")])
