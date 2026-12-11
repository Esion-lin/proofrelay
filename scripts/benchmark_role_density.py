"""Three verifiers of the same captured archive, policy, and genuine finalized history."""

import argparse
import hashlib
from itertools import combinations, permutations
from pathlib import Path
import random
import struct
import tempfile

import benchmark_paired_clients as p

WORK = p.ROOT / "runs/role-index-v1"
FIX = p.ROOT / "fixtures/paired-clients-v1"
METHODS = ("relay", "index", "scan")


def prepare(work):
    keys = work / "keys256"
    for j, name in enumerate(p.CASES):
        case = p.source(name)
        arc = case / "archive"
        n = p.read(case / "receiver/expected.json")["steps"]
        dest = work / name
        dest.mkdir()
        info = {}
        order = ["index", "relay"] if j % 2 == 0 else ["relay", "index"]
        for m in order:
            op, k = ("index-prove", keys) if m == "index" else ("prove", p.KEYS)
            info[m] = p.invoke(op, arc, n, k, dest / m)
            if m == "index":
                material = p.invoke("index-material", arc, n, 256, dest / "lists")
            else:
                material = p.invoke("open-all", arc, n, 256, dest / "paths")
            info[m]["material"] = material
            print(name, m, round(info[m]["wall_ms"]), flush=True)
        chunks, cost = p.timed(p.compact_rows, arc, n)
        assert b"".join(chunks) == (case / "wire/compact.bin").read_bytes()
        info["scan"] = {"wall_ms": 0, "encode_ms": cost}
        assert info["relay"]["view_root"] == info["index"]["view_root"]
        p.dump(dest / "production.json", info)


def profiles():
    # Two independent readers. Rotating worker membership exposes layout sensitivity.
    # At the two endpoints all workers, or the coordinator, are the only such sets.
    return [
        (
            "workers" + str(k),
            {"A": list(range(8, 8 - k, -1)), "B": list(range(1, k + 1))},
        )
        for k in range(1, 9)
    ] + [("coordinator", {"A": [0], "B": [0]})]


def exhaustive_profiles():
    """Pair random distinct subsets of the same number of roles; repeat singleton strata."""
    result = []
    rng = random.Random(16753)
    for k in range(1, 9):
        sets = list(combinations(range(1, 9), k))
        rng.shuffle(sets)
        for j in range(0, len(sets), 2):
            left, right = sets[j], sets[min(j + 1, len(sets) - 1)]
            result.append(
                (f"workers{k}-pair{j//2}", {"A": list(left), "B": list(right)})
            )
    result.append(("coordinator", {"A": [0], "B": [0]}))
    return result


def served_index(lists, heads, selected):
    mask = sum(1 << r for r in selected)
    wire = bytearray(struct.pack("<H", mask))
    for r, data in enumerate(lists):
        if r in selected:
            wire.extend(data)
        elif data:
            wire.extend(heads[32 * r : 32 * r + 32])
    return bytes(wire)


def make_evidence(dest, roles, selected, lists, heads, chunks):
    chosen = [i for i, r in enumerate(roles) if r in selected]
    joint, jm = p.timed(p.joint_opening, dest / "paths", chosen)
    indexed, im = p.timed(served_index, lists, heads, selected)

    def scan():
        return b"".join(
            row[-128:] if r in selected else hashlib.sha256(row[-128:]).digest()
            for r, row in zip(roles, chunks)
        )

    side, sm = p.timed(scan)
    return (
        chosen,
        {"relay": joint, "index": indexed, "scan": side},
        {"relay": jm, "index": im, "scan": sm},
    )


def measure_case(work, name, reps, exhaustive=False):
    case = p.source(name)
    arc = case / "archive"
    recv = case / "replay-receiver"
    dest = work / name
    fix = FIX / name
    keys = work / "keys256"
    rec = fix / "record.json"
    meta = p.read(fix / "manifest.json")
    n = p.read(recv / "expected.json")["steps"]
    roles = p.role_map(arc, n)
    chunks = p.compact_rows(arc, n)
    statements = case / "wire/statements.bin"
    assert b"".join(row[:-128] for row in chunks) == statements.read_bytes()
    lists = [(dest / "lists" / f"{r}.bin").read_bytes() for r in range(16)]
    heads = (dest / "lists/heads.bin").read_bytes()
    cert_sizes = {
        m: sum(f.stat().st_size for f in (dest / m).iterdir())
        for m in ("index", "relay")
    }
    outcome = dict(
        case=name,
        n=n,
        root=meta["root"],
        roles=roles,
        certificate_bytes=cert_sizes,
        production=p.read(dest / "production.json"),
        profiles={},
        repetitions=reps,
    )
    monitor = p.invoke("compact-replay", recv, p.KEYS, rec, case / "wire/compact.bin")
    assert monitor["root"] == meta["root"] and monitor["execution_authorized"]
    outcome["monitor"] = monitor
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        paths = {}
        for tag, readers in (exhaustive_profiles() if exhaustive else profiles()):
            entry = dict(clients={}, trials=[])
            outcome["profiles"][tag] = entry
            for w, selected in readers.items():
                path = temp / (tag + w)
                path.mkdir()
                history = fix / w / "history"
                original = p.read(history)
                assert (
                    original["checkpoint_id"] == meta["checkpoint_id"]
                    and original["tip"] >= original["registered_at"] + 3
                )
                p.dump(
                    path / "policy",
                    dict(
                        start=original["registered_at"], window=3, eager_roles=selected
                    ),
                )
                chosen, wires, assembly = make_evidence(
                    dest, roles, selected, lists, heads, chunks
                )
                for m, data in wires.items():
                    (path / m).write_bytes(data)
                common = rec.stat().st_size + history.stat().st_size
                sizes = {
                    m: len(wires[m])
                    + common
                    + (statements.stat().st_size if m == "scan" else cert_sizes[m])
                    for m in METHODS
                }
                entry["clients"][w] = dict(
                    k=len(chosen), roles=selected, bytes=sizes, serve_ms=assembly
                )
                paths[tag, w] = path

        def verify(tag, w, m):
            path = paths[tag, w]
            hist = fix / w / "history"
            if m == "scan":
                val = p.invoke(
                    "compact-policy",
                    recv,
                    p.KEYS,
                    rec,
                    path / "policy",
                    hist,
                    statements,
                    path / m,
                )
            else:
                op, k = (
                    ("index-decision", keys)
                    if m == "index"
                    else ("multi-batch", p.KEYS)
                )
                val = p.invoke(
                    op, recv, k, rec, dest / m, path / "policy", hist, path / m
                )
            assert val["root"] == meta["root"] and val["view"] == monitor["view"]
            assert (
                val["state"] == "final-monitored"
                and val["covered_required"]
                == val["required_slots"]
                == outcome["profiles"][tag]["clients"][w]["k"]
            )
            return {k: val[k] for k in ("cpu_ms", "wall_ms", "elapsed_ms")}

        schedule = list(permutations(METHODS))
        rng = random.Random(7439 + p.CASES.index(name))
        for trial in range(reps):
            tags = list(outcome["profiles"])
            rng.shuffle(tags)
            for j, tag in enumerate(tags):
                for m in schedule[(trial + j + p.CASES.index(name)) % len(schedule)]:
                    sample = p.paired(
                        ["A", "B"] if trial % 2 == 0 else ["B", "A"],
                        lambda w: verify(tag, w, m),
                    )
                    outcome["profiles"][tag]["trials"].append(
                        dict(method=m, rep=trial, **sample)
                    )
    return outcome


def bytes_all(work, name):
    # For every legal worker union serialize exactly the same wire as a served client.
    dest = work / name
    case = p.source(name)
    fix = FIX / name
    n = p.read(case / "receiver/expected.json")["steps"]
    roles = p.role_map(case / "archive", n)
    chunks = p.compact_rows(case / "archive", n)
    lists = [(dest / "lists" / f"{i}.bin").read_bytes() for i in range(16)]
    heads = (dest / "lists/heads.bin").read_bytes()
    counts = {
        m: sum(f.stat().st_size for f in (dest / m).iterdir())
        for m in ("relay", "index")
    }
    total = (fix / "record.json").stat().st_size + (fix / "A/history").stat().st_size
    cases = []
    for mask in [mask << 1 for mask in range(1, 256)] + [1]:
        selected = [j for j in range(9) if mask & (1 << j)]
        slots, wires, _ = make_evidence(dest, roles, selected, lists, heads, chunks)
        base = (case / "wire/statements.bin").stat().st_size
        sizes = {
            m: total + len(w) + (base if m == "scan" else counts[m])
            for m, w in wires.items()
        }
        cases.append(dict(roles=selected, k=len(slots), bytes=sizes))
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "phase", choices=["setup", "prepare", "measure", "bytes", "time-all"]
    )
    parser.add_argument("--work", type=Path, default=WORK)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--reps", type=int, default=9)
    args = parser.parse_args()
    if args.phase == "setup":
        args.work.mkdir(parents=True, exist_ok=True)
        p.dump(
            args.work / "setup.json",
            p.invoke(
                "index-setup",
                p.source(p.CASES[0]) / "archive",
                190,
                256,
                128,
                args.work / "keys256",
            ),
        )
    elif args.phase == "prepare":
        prepare(args.work)
    else:
        if args.out is None:
            parser.error("--out is required for measurements")
        result = dict(
            binary_sha256=p.sha(p.BINARY.read_bytes()),
            setup=p.read(args.work / "setup.json"),
            index_pk_bytes=(args.work / "keys256/source.pk").stat().st_size,
            cases={},
        )
        for name in p.CASES:
            result["cases"][name] = (
                bytes_all(args.work, name)
                if args.phase == "bytes"
                else measure_case(args.work, name, args.reps, args.phase == "time-all")
            )
            p.dump(args.out, result)
            print(args.phase, name, flush=True)
