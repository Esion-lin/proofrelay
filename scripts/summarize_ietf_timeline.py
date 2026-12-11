"""Compare observed decision waits; calendar counterfactuals use preprovisioned keys."""

from statistics import median
import json

import ietf_timeline as t


def summarize(raw, continuous):
    p = raw["preparation"]
    common = p["common"]
    board = raw["board"]
    base = (
        p["import_ms"]
        + common["approve_and_receiver_ms"]
        + common["capture"]["wall_ms"]
        + common["pack_ms"]
        + common["role_lookup_ms"]
        + board["publish_ms"]
        + board["monitor_ms"]
        + board["tick_ms"]
    )
    prep = {"scan": raw["scan_cache_ms"]}
    for m, cost in p["arms"].items():
        prep[m] = cost["proof"]["wall_ms"] + cost["serving_material"]["wall_ms"]
    total = {m: (base + cost) / 1000 for m, cost in prep.items()}
    # Import and context installation are measured separately from the continuous cold run.
    earliest = {
        m: (
            p["import_ms"]
            + common["approve_and_receiver_ms"]
            + c["from_packets_to_ready_ms"]
        )
        / 1000
        for m, c in continuous.items()
    }
    clients = []
    for c in raw["clients"]:
        rows = c["trials"]
        times = {
            m: {r["rep"]: r["response_ms"] for r in rows if r["method"] == m}
            for m in prep
        }
        assert len({tuple(sorted(r)) for r in times.values()}) == 1
        med = {m: median(r.values()) for m, r in times.items()}
        savings = {
            m: median([times[m][i] - times["relay"][i] for i in times[m]])
            for m in ("scan", "index")
        }
        clients.append(
            dict(
                team=c["team"],
                slots=c["slots"],
                ticket=c["ticket"],
                samples=len(times["relay"]),
                ready_ms=med,
                median_paired_ms_saved_by_relay=savings,
                ready_bytes={
                    m: next(r["bytes"] for r in rows if r["method"] == m) for m in times
                },
                remaining_seconds={
                    m: c["seconds_from_publication"] - s for m, s in earliest.items()
                },
            )
        )
    return dict(
        steps=p["n"],
        common_import_s=p["import_ms"] / 1000,
        stage_sum_s=total,
        arm_ready_s=earliest,
        clients=clients,
        proof_s={m: a["proof"]["wall_ms"] / 1000 for m, a in p["arms"].items()},
        setup_s={m: a["wall_ms"] / 1000 for m, a in p.get("setup", {}).items()},
        incremental_ready_ms=prep,
    )


if __name__ == "__main__":
    out = t.ROOT / "results"
    names = {
        "inventory": "ietf-review-inventory-v1",
        "lifecycle": "ietf-audit-timeline-v1",
    }
    cold = json.loads((out / "ietf-cold-timeline-v1.json").read_bytes())
    result = {
        k: summarize(json.loads((out / (name + ".json")).read_bytes()), cold[k])
        for k, name in names.items()
    }
    (out / "ietf-timeline-summary-v1.json").write_bytes(t.encode(result))
    print(t.encode(result).decode())
