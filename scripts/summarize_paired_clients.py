"""Reduce the three paired archives equally; retain per-archive statistics for audit."""

import argparse
import json
from pathlib import Path
from statistics import median

D = Path(__file__).resolve().parents[1] / "results"


def summarize(directory=D):
    def load(name):
        return json.loads((directory / name).read_bytes())

    results = load("paired-clients-nov26.json")
    cold = load("paired-cold-nov26.json")["cases"]
    fault = load("paired-challenge-nov26.json")
    rows = []
    assert len(results["cases"]) == 3 and len(cold) == 9 and fault["n"] == 191
    for case in results["cases"]:
        p = case["prepare"]
        n = p["n"]
        r = {"case": case["case"], "n": n, "slots": {}, "methods": {}}
        wire = case["per_client_bytes"]
        board = case["publish_ms"]
        proof = p["prove"]["wall_ms"]
        r["proof_ms"] = proof
        r["publication_ms"] = board
        r["monitor_ms"] = case["monitor"]["verify"]["wall_ms"]
        r["availability_bytes"] = case["publication_bytes"]
        r["source_and_publication_ms"] = proof + board
        r["capture_ms"] = p["capture"]["wall_ms"]
        r["index_ms"] = p["index"]["wall_ms"] + case["index_roles_ms"]
        r["history_read_ms"] = case["history_reads"]["pair_ms"]
        r["join_assembly_ms"] = sum(case["opening_assembly_ms"].values())
        r["core_bytes"] = case["core_bytes"]
        r["counts"] = p["check"]["role_counts"]
        r["slots"] = {w: len(case["roster"][w]["indices"]) for w in ("A", "B")}
        for method in ("full", "scan", "multi"):
            trials = [t for t in case["trials"] if t["method"] == method]
            assert len(trials) == results["repetitions"]
            [t0] = [t for t in cold if t["case"] == r["case"] and t["method"] == method]
            r0 = t0["decisions"]["clients"]
            if method == "multi":
                r["cold_source_ms"] = t0["proof"]["wall_ms"]
                r["cold_source_and_publication_ms"] = r["cold_source_ms"] + t0["publish_ms"]
            v = {}
            r["methods"][method] = v
            for w in ("A", "B"):
                assert all(
                    t["clients"][w]["execution_authorized"]
                    and t["clients"][w]["view"] == p["check"]["view"]
                    for t in trials
                )
                if method != "full":
                    assert all(
                        t["clients"][w]["checked_distinct"] == r["slots"][w]
                        for t in trials
                    )
                v[w + "_ready_ms"] = median(t["clients"][w]["wall_ms"] for t in trials)
                v[w + "_cold_ms"] = r0[w]["first_ms"]
            v["pair_ready_ms"] = median(t["pair_ms"] for t in trials)
            v["pair_cold_ms"] = max(r0[w]["first_ms"] for w in ("A", "B"))
            v["pair_ready_cpu_ms"] = median(
                sum(vv["cpu_ms"] for vv in t["clients"].values()) for t in trials
            )
            v["bytes"] = sum(wire[w][method] for w in ("A", "B"))
            v["full_slots"] = 2 * n if method == "full" else sum(r["slots"].values())
            v["cold_pub_ms"] = t0["publish_ms"]
            v["cold_monitor_ms"] = (
                0 if t0["monitor"] is None else t0["monitor"]["wall_ms"]
            )
        r["multi_core_once_bytes"] = r["methods"]["multi"]["bytes"] - case["core_bytes"]
        r["reduced_bytes_percent"] = 100 * (
            1 - r["methods"]["multi"]["bytes"] / r["methods"]["full"]["bytes"]
        )
        r["scan_reduced_bytes_percent"] = 100 * (
            1 - r["methods"]["multi"]["bytes"] / r["methods"]["scan"]["bytes"]
        )
        rows.append(r)
    methods = {
        m: {k: median(r["methods"][m][k] for r in rows) for k in rows[0]["methods"][m]}
        for m in rows[0]["methods"]
    }
    aux = {
        k: median(r[k] for r in rows)
        for k in rows[0]
        if isinstance(rows[0][k], (int, float))
    }
    curve = {k: aux["cold_source_and_publication_ms"] / k / 1000 for k in (2, 5, 10)}
    out = dict(
        per_archive=rows,
        methods=methods,
        medians=aux,
        shared_source_and_publication_seconds_per_client=curve,
        challenge_post_ms=fault["challenge_post_ms"],
        challenge_prepare_ms=fault["build"]["wall_ms"],
        challenge_judge_ms=fault["judge"]["wall_ms"],
    )
    (directory / "paired-summary-nov26.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=D)
    print(json.dumps(summarize(parser.parse_args().directory)["methods"], indent=2))
