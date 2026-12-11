"""Reduce by archive before combining. Exhaustive byte rankings are separate from timed policies."""

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from statistics import median

import benchmark_role_density as bench

p = bench.p
METHODS = bench.METHODS


def check_wire_formula(name, entries, case):
    n = case["n"]
    rows = p.compact_rows(p.source(name) / "archive", n)
    forks = sum(bool(row[0] & 128) for row in rows)
    common = sum(
        (bench.FIX / name / f).stat().st_size for f in ("record.json", "A/history")
    )
    roles = case["roles"]
    for e in entries:
        selected = set(e["roles"])
        nodes = {i for i, r in enumerate(roles) if r in selected}
        k = len(nodes)
        hidden = len(set(roles) - selected)
        frontier = 0
        for _ in range(8):
            frontier += sum((i ^ 1) not in nodes for i in nodes)
            nodes = {i // 2 for i in nodes}
        expected = {
            "relay": common + 196 + 964 * k + 32 * frontier,
            "index": common + 226 + 964 * k + 32 * hidden,
            "scan": common + 195 * n + 8 * forks + 96 * k,
        }
        assert expected == e["bytes"]
    return {
        "checked": len(entries),
        "n": n,
        "forks": forks,
        "occupied_roles": len(set(roles)),
    }


def summarize(folder):
    measured = p.read(folder / "role-density-measure-nov26.json")
    enumerated = p.read(folder / "role-density-bytes-nov26.json")
    assert set(measured["cases"]) == set(enumerated["cases"]) == set(p.CASES)
    report = {"profiles": {}, "byte_ranks": {}, "production": {}}
    report["wire_formula"] = {}
    methods_cmp = list(combinations(METHODS, 2))
    for name, entries in enumerated["cases"].items():
        assert len(entries) == 256 and len({tuple(e["roles"]) for e in entries}) == 256
        measured_case = measured["cases"][name]
        report["wire_formula"][name] = check_wire_formula(name, entries, measured_case)
        lookup = {tuple(sorted(e["roles"])): e["bytes"] for e in entries}
        for group in measured_case["profiles"].values():
            for c in group["clients"].values():
                expected = lookup[tuple(sorted(c["roles"]))]
                # Both clients read histories from the same checkpoint. Their normalized sizes match.
                assert c["bytes"] == expected

    for a, b in methods_cmp:
        ranks = defaultdict(lambda: {a: 0, b: 0, "tie": 0})
        for entries in enumerated["cases"].values():
            for e in entries:
                x, y = e["bytes"][a], e["bytes"][b]
                ranks[e["k"]][a if x < y else b if x > y else "tie"] += 1
        report["byte_ranks"][a + "_" + b] = dict(sorted(ranks.items()))
    for m in METHODS:
        issued = [c["production"][m] for c in measured["cases"].values()]
        report["production"][m] = {
            "proof_s": median(c["wall_ms"] for c in issued) / 1000,
            "archive_proof_s": [c["wall_ms"] / 1000 for c in issued],
            "material_ms": median(
                (c["material"]["wall_ms"] if m != "scan" else c["encode_ms"])
                for c in issued
            ),
        }
    for tag, _ in bench.profiles():
        rows = {}
        for name, c in measured["cases"].items():
            group = c["profiles"][tag]
            trials = group["trials"]
            row = {"k": [cl["k"] for cl in group["clients"].values()]}
            for m in METHODS:
                data = [t for t in trials if t["method"] == m]
                assert len(data) == c["repetitions"]
                ready = median(t["pair_ms"] for t in data)
                serve = sum(cl["serve_ms"][m] for cl in group["clients"].values())
                prod = c["production"][m]
                material = (
                    prod["material"]["wall_ms"] if m != "scan" else prod["encode_ms"]
                )
                row[m] = {
                    "pair_ms": ready,
                    "pair_bytes": sum(
                        cl["bytes"][m] for cl in group["clients"].values()
                    ),
                    "staged_s": (prod["wall_ms"] + material + serve + ready) / 1000,
                    "individual_ms": {
                        w: median(t["clients"][w]["wall_ms"] for t in data)
                        for w in ("A", "B")
                    },
                }
            for a, b in methods_cmp:
                times = lambda m: {
                    t["rep"]: t["pair_ms"] for t in trials if t["method"] == m
                }
                u, v = times(a), times(b)
                diffs = [u[k] - v[k] for k in u]
                row[a + "_" + b] = {
                    "delta_ms": median(diffs),
                    "wins": sum(x < 0 for x in diffs),
                }
            rows[name] = row
        summary = {
            m: {
                key: median(row[m][key] for row in rows.values())
                for key in ("pair_ms", "pair_bytes", "staged_s")
            }
            for m in METHODS
        }
        for a, b in methods_cmp:
            key = a + "_" + b
            summary[key] = {
                "paired_delta_ms": [
                    round(row[key]["delta_ms"], 3) for row in rows.values()
                ],
                "wins": sum(row[key]["wins"] for row in rows.values()),
            }
        report["profiles"][tag] = {"archives": rows, "medians": summary}
    return report


def exhaustive_timing(data):
    comparisons = list(combinations(METHODS, 2))
    groups = {}
    overall = {}
    for name, case in data["cases"].items():
        roster = set()
        for tag, group in case["profiles"].items():
            trials = group["trials"]
            med = {
                m: median(t["pair_ms"] for t in trials if t["method"] == m)
                for m in METHODS
            }
            for client in group["clients"].values():
                roster.add(tuple(sorted(client["roles"])))
            tier = tag.split("-")[0]
            for left, right in comparisons:
                key = left + "_" + right
                winner = (
                    left
                    if med[left] < med[right]
                    else right if med[right] < med[left] else "tie"
                )
                for container in (groups.setdefault(tier, {}), overall):
                    bins = container.setdefault(key, {left: 0, right: 0, "tie": 0})
                    bins[winner] += 1
        assert len(roster) == 256 and len(case["profiles"]) == 129
    return dict(groups=groups, overall=overall, archives=len(data["cases"]))


def graph(report, path):
    keys = [f"{m}_{metric}" for metric in ("KiB", "ms") for m in METHODS]
    lines = ["slots " + " ".join(keys)]
    for tag, _ in bench.profiles():
        g = report["profiles"][tag]
        k = int(median(v for row in g["archives"].values() for v in row["k"]))
        ms = g["medians"]
        values = [ms[m]["pair_bytes"] / 1024 for m in METHODS] + [
            ms[m]["pair_ms"] for m in METHODS
        ]
        lines.append(str(k) + " " + " ".join(f"{x:.4f}" for x in values))
    path.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=p.ROOT / "results")
    parser.add_argument("--plot-data", type=Path)
    args = parser.parse_args()
    summary = summarize(args.directory)
    time_all = args.directory / "role-density-time-all-nov26.json"
    if time_all.exists():
        data = p.read(time_all)
        if len(data["cases"]) == len(p.CASES):
            summary["exhaustive_timing"] = exhaustive_timing(data)
    cold = args.directory / "role-density-cold-nov26.json"
    if cold.exists():
        rows = p.read(cold)["cases"]
        if len(rows) == 9:
            summary["cold_ms"] = {
                m: median(
                    max(d["first_ms"] for d in t["decisions"]["clients"].values())
                    for t in rows
                    if t["method"] == m
                )
                for m in ("multi-batch", "index", "scan")
            }
    if args.plot_data:
        graph(summary, args.plot_data)
    p.dump(args.directory / "role-density-summary-nov26.json", summary)
    for tag, profile in summary["profiles"].items():
        v = profile["medians"]
        print(
            tag,
            [
                (
                    m,
                    round(v[m]["pair_bytes"] / 1024, 2),
                    round(v[m]["pair_ms"], 2),
                    round(v[m]["staged_s"], 3),
                )
                for m in METHODS
            ],
            {a + "_" + b: v[a + "_" + b] for a, b in combinations(METHODS, 2)},
        )
    print("production", summary["production"])
    print("byte ranks", summary["byte_ranks"])
