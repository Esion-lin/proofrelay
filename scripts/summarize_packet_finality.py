"""Recompute the role-coverage comparison from the recorded complete client checks."""
import json
from pathlib import Path
from statistics import median

root = Path(__file__).resolve().parents[1]/"results/role-finality-v1"
population = json.loads((root/"population.json").read_bytes())
cases = [json.loads((root/f"{name}.json").read_bytes()) for name in population["cases"]]
rows = []
total = 0
for tasks in (8, 16, 32, 64):
    group = [c for c in cases if int(c["case"].split("-")[1]) == tasks]
    assert len(group) == 3
    for policy in ("worker", "coordinator"):
        profiles = [c["profiles"][policy] for c in group]
        row = {"tasks":tasks, "policy":policy, "required_slots":[d["required"] for d in profiles]}
        for method in ("multi", "leaf-scan", "select", "scan"):
            trials = [d["measurements"][method] for d in profiles]
            for d, series in zip(profiles, trials):
                assert len(series)==4 and all(r["execution_authorized"] and r["covered_required"]==d["required"] for r in series)
                total += len(series)
            row[method] = {"payload_bytes":median(d["payload_bytes"][method] for d in profiles),
                           "ms":round(median(median(r["elapsed_ms"] for r in series) for series in trials), 2)}
        rows.append(row)
assert total == 384
print(json.dumps({"workflows":len(cases),"local_decisions":total,"new_model_calls":0,
                  "common_source_checkpoint_bytes":sorted({c["checkpoint_and_source_bytes"] for c in cases}),
                  "summary":rows},indent=2))
