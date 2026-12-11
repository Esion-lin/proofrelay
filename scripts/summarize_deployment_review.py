"""Recompute the reviewer-facing figures from retained executions, without secret material."""
import json
import statistics
from pathlib import Path

V = Path(__file__).resolve().parents[1]
runs = V / "results/deployment-inputs"
results = V / "results"

def read(path):
    return json.loads(path.read_bytes())

def grouped(rows, field):
    return statistics.median(statistics.median(t["elapsed_ms"] for t in r["checks"][field]) for r in rows)

cost = read(runs/"review-nov25-cost/observations.json")
roles = read(runs/"review-nov25-delegation/observations.json")
large = [r for r in roles["cases"] if r["capacity"]==256]
board = read(results/"quorum-board-nov25.json")["observations"]
good = [r for r in board if not r["negative"]]
assert len(large)==3 and len(good)==3 and len(roles["cases"])==12
thresholds = {}
for metric in ("cpu_process_ms", "elapsed_process_ms"):
    thresholds[metric] = {ref:[r["break_even"][metric][ref] for r in cost["cases"]]
                          for ref in ("aggregate","compact")}
controls = read(results/"delegation-controls-nov25.json")
assert all("diagnostic" not in v["result"] or "No such file" not in v["result"]["diagnostic"] for v in controls.values())
resource = {}
for trial in ("wrapper-probe", "wrapper-setup", "bridge512", "bridge512-18g"):
    data=read(runs/f"review-nov25-{trial}/observations.json")
    resource[trial]={k:data[k] for k in ("wall_guard_per_stage_s","rss_guard_bytes","rows","executables")}
finqa = read(results/"finqa-review-nov25.json")
summary = {
    "cost_protocol":"Same 190, 190 and 191 event archives, one cold preparation per method, six whole-process checks per method and workflow. CPU is user+system from wait4. Warm approved keys/codec installation, network and common recording excluded. Compact incremental preparation set to zero.",
    "cost_cases":[r["case"] for r in cost["cases"]], "per_workflow_uncached_checks_to_break_even":thresholds,
    "matched_roles":{"archives":12,"largest":3,"full_issue_ms":statistics.median(r["issue_full"]["elapsed_ms"] for r in large),
        "full_client_ms":grouped(large,"full"),"full_verdict_bytes":statistics.median(r["full_bytes"] for r in large),
        "native_issue_ms":statistics.median(r["issue_native"]["elapsed_ms"] for r in large),"native_client_ms":grouped(large,"native"),
        "native_client_bytes":statistics.median(r["native_total_bytes"] for r in large),
        "independent_audit_ms":statistics.median(r["audit"]["audit_ms"] for r in large)},
    "finqa":[{k:r[k] for k in ("topology","events","ids","calls","correct","dataset_sha256","framework")} for r in finqa],
    "quorum_board":{"median_ms":{k:statistics.median(r[k] for r in good) for k in
        ("publish_ms","fetch_ms","history_ms","full_monitor_ms","unsigned_projection_verification_ms")},
        "challenged_after_one_member_stopped":board[-1]},
    "bounded_resource_probes":resource,"first_completed_fullbatch_compile":read(runs/"review-nov25-wrappers/batch-compile/manifest.json"),
    "controls":{"total":len(controls),"accepted":sum(r["accepted"] for r in controls.values()),"rejected":sum(not r["accepted"] for r in controls.values())},
    "measurement_binary_sha256":cost["binary_sha256"],
    "raw_files":["results/deployment-inputs/review-nov25-cost/observations.json","results/deployment-inputs/review-nov25-delegation/observations.json",
                 "results/quorum-board-nov25.json","results/finqa-review-nov25.json","results/delegation-controls-nov25.json"]
}
(results/"deployment-review-nov25.json").write_text(json.dumps(summary,indent=2)+"\n")
