"""Replay one dated IETF docket with no subsequent ticket as input to issuance."""

import argparse
import hashlib
import json
import platform
import shutil
import sys
import subprocess
import tempfile
import time
from pathlib import Path

import benchmark_olas as o
import benchmark_paired_clients as p
from benchmark_role_density import served_index
import ietf_timeline as t

METHODS = ("relay", "index", "scan")
KEYS = {
    "relay": p.ROOT / "runs/role-finality-v1/keys256",
    "index": p.ROOT / "runs/role-index-v1/keys256",
}
OUT = p.ROOT / "results/ietf-audit-timeline-v1.json"
DEFAULT = p.ROOT / "runs/ietf-timeline-v1"
CLOCK = time.perf_counter


def ms(start):
    return (CLOCK() - start) * 1000


def issue(work, archive):
    work.mkdir(parents=True, exist_ok=True)
    tasks = t.archive_tasks(archive)
    start = CLOCK()
    subprocess.run(
        list(
            map(
                str,
                [
                    sys.executable,
                    p.ROOT / "scripts/run_grounded_agents.py",
                    "--ietf-archive",
                    archive,
                    "--agents",
                    max(r["role"] for r in tasks),
                    "--issuer",
                    o.ISSUER,
                    "--binary",
                    p.BINARY,
                    "--output",
                    work / "issued",
                ],
            )
        ),
        env=p.ENV,
        check=True,
    )
    p.dump(work / "import.json", dict(wall_ms=ms(start)))


def prepare(w, archive, keys, capacity):
    # This phase consumes only pre-cutoff inputs. Neither subsequent client ticket enters it.
    orig = w / "issued"
    arc = orig / "bundle"
    exe = p.read(orig / "execution.json")
    n = len(exe["events"])
    tasks = t.archive_tasks(archive)
    assert (
        exe["actual_model_calls"] == 0
        and exe["final_value"] == len(tasks)
        and n == 3 * len(tasks) - 2
    )
    # Circuit keys are provisioning. Record newly generated setups outside the issuance timer.
    setup = {}
    prog = 1 << (2 * len(tasks) - 2).bit_length()
    for method, path in keys.items():
        if not path.exists():
            setup[method] = p.invoke(
                "setup" if method == "relay" else "index-setup",
                arc,
                n,
                capacity,
                prog,
                path,
            )
        assert p.read(path / "manifest.json")["bounds"] == {
            "events": capacity,
            "program": prog,
        }
    start = CLOCK()
    shutil.copyfile(
        orig / "source-approval-descriptor.json",
        arc / "source-approval-descriptor.json",
    )
    o.single("cache-source", arc)
    o.receiver(arc, w / "receiver", n)
    common = {"approve_and_receiver_ms": ms(start)}
    common["capture"] = p.invoke(
        "capture", arc, n, keys["relay"], orig / "issuer-private", w / "record.json"
    )
    start = CLOCK()
    chunks = p.compact_rows(arc, n)
    (w / "compact.bin").write_bytes(b"".join(chunks))
    (w / "statements.bin").write_bytes(b"".join(c[:-128] for c in chunks))
    common["pack_ms"] = ms(start)
    roles, common["role_lookup_ms"] = p.timed(p.role_map, arc, n)
    p.dump(w / "roles.json", roles)
    arm = {}
    for name, op, material in [
        ("relay", "prove", "open-all"),
        ("index", "index-prove", "index-material"),
    ]:
        arm[name] = {}
        arm[name]["proof"] = p.invoke(op, arc, n, keys[name], w / name)
        arm[name]["serving_material"] = p.invoke(
            material, arc, n, capacity, w / (name + "-material")
        )
    assert arm["relay"]["proof"]["view_root"] == arm["index"]["proof"]["view_root"]
    ck = p.invoke(
        "check", w / "receiver", keys["relay"], w / "record.json", w / "relay"
    )
    p.dump(
        w / "preparation.json",
        dict(
            n=n,
            capacity=capacity,
            setup=setup,
            common=common,
            arms=arm,
            checkpoint=ck["checkpoint_id"],
            root=p.read(w / "record.json")["root"],
            view=ck["view"],
            import_ms=p.read(w / "import.json")["wall_ms"],
        ),
    )


def benchmark(w, etcd, reps, archive, keys, capacity, output):
    info = p.read(w / "preparation.json")
    roles = p.read(w / "roles.json")
    receiver = w / "receiver"
    rec = w / "record.json"
    wire = (w / "compact.bin").read_bytes()
    chunks = p.compact_rows(w / "issued/bundle", info["n"])
    assert b"".join(chunks) == wire
    start = CLOCK()
    compact_parts = [(c[-128:], hashlib.sha256(c[-128:]).digest()) for c in chunks]
    scan_cache_ms = ms(start)
    heads = (w / "index-material/heads.bin").read_bytes()
    lists = [(w / f"index-material/{i}.bin").read_bytes() for i in range(16)]
    raw = p.read(archive)
    teams = sorted({t.role(r) for r in raw["events"]})
    cert = {
        m: sum(f.stat().st_size for f in (w / m).iterdir()) for m in ("relay", "index")
    }
    prefix = p.case_slot(w)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        with p.board.local_cluster(etcd, tmp) as (nodes, _):
            reg, publish_ms = p.timed(
                p.publication, nodes, prefix, info["checkpoint"], wire
            )

            def monitor():
                data, rev = p.exact(nodes[2], prefix + "archive")
                assert rev == reg and data == wire
                (tmp / "monitor-wire").write_bytes(data)
                result = p.invoke(
                    "compact-replay", receiver, keys["relay"], rec, tmp / "monitor-wire"
                )
                assert (
                    result["execution_authorized"]
                    and result["root"] == info["root"]
                    and result["view"] == info["view"]
                )
                return result

            monitored, monitor_ms = p.timed(monitor)
            start = CLOCK()
            for i in range(3):
                assert p.board.create(nodes[0], prefix + f"tick/{i}", b"1").get(
                    "succeeded"
                )
            tick_ms = ms(start)
            results = []
            retained = w / "decisions"
            retained.mkdir(exist_ok=True)
            # First read the scheduled tickets after both proofs already exist.
            for j, req in enumerate(p.read(t.FIX / "requests.json")[:2]):
                selected = [1 + teams.index(req["team"])]
                indices = [i for i, r in enumerate(roles) if r in selected]
                assert len(indices) == sum(
                    t.role(e) == req["team"] for e in raw["events"]
                )
                policy, hist, side = [
                    tmp / f"{j}-{s}" for s in ("policy", "history", "side")
                ]
                trials = []
                for rep in range(reps):
                    for method in METHODS[(rep + j) % 3 :] + METHODS[: (rep + j) % 3]:
                        start = CLOCK()
                        h = p.history_at(nodes[j], prefix, info["checkpoint"])
                        assert (
                            h["registered_at"] == reg
                            and h["tip"] >= reg + 3
                            and not h["events"]
                        )
                        p.dump(hist, h)
                        p.dump(policy, dict(start=reg, window=3, eager_roles=selected))
                        chosen = [i for i, r in enumerate(roles) if r in selected]
                        if method == "relay":
                            data = p.joint_opening(
                                w / "relay-material", chosen, capacity
                            )
                        elif method == "index":
                            data = served_index(lists, heads, selected)
                        else:
                            data = b"".join(
                                original if r in selected else digest
                                for (original, digest), r in zip(compact_parts, roles)
                            )
                        side.write_bytes(data)
                        if method == "scan":
                            result = p.invoke(
                                "compact-policy",
                                receiver,
                                keys["relay"],
                                rec,
                                policy,
                                hist,
                                w / "statements.bin",
                                side,
                            )
                        else:
                            op = (
                                "multi-batch" if method == "relay" else "index-decision"
                            )
                            result = p.invoke(
                                op,
                                receiver,
                                keys[method],
                                rec,
                                w / method,
                                policy,
                                hist,
                                side,
                            )
                        response = ms(start)
                        assert (
                            result["state"] == "final-monitored"
                            and result["root"] == info["root"]
                            and result["view"] == info["view"]
                        )
                        assert (
                            result["covered_required"]
                            == result["required_slots"]
                            == len(indices)
                        )
                        size = len(data) + hist.stat().st_size + rec.stat().st_size
                        size += (
                            (w / "statements.bin").stat().st_size
                            if method == "scan"
                            else cert[method]
                        )
                        if rep == 0:
                            folder = retained / str(req["ticket"])
                            folder.mkdir(exist_ok=True)
                            shutil.copyfile(hist, folder / "history")
                            shutil.copyfile(policy, folder / "policy")
                            shutil.copyfile(side, folder / method)
                        trials.append(
                            dict(
                                rep=rep,
                                method=method,
                                response_ms=response,
                                verify_ms=result["wall_ms"],
                                bytes=size,
                            )
                        )
                results.append(
                    dict(
                        ticket=req["ticket"],
                        team=req["team"],
                        seconds_from_publication=req["seconds_from_publication"],
                        slots=len(indices),
                        role=selected[0],
                        trials=trials,
                    )
                )
    out = dict(
        platform=platform.platform(),
        binary_sha256=p.sha(p.BINARY.read_bytes()),
        draft_sha256=raw["revision_sha256"],
        docket_sha256=p.sha(archive.read_bytes()),
        compact_sha256=p.sha(wire),
        proof_sha256={m: p.sha((w / m / "source.bin").read_bytes()) for m in keys},
        etcd_sha256=p.sha(etcd.read_bytes()),
        scan_cache_ms=scan_cache_ms,
        preparation=info,
        board=dict(
            publish_ms=publish_ms,
            monitor_ms=monitor_ms,
            monitor=monitored,
            tick_ms=tick_ms,
        ),
        clients=results,
    )
    output.write_bytes(t.encode(out))
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("phase", choices=["issue", "prepare", "bench"])
    ap.add_argument(
        "--dataset", choices=["lifecycle", "inventory"], default="lifecycle"
    )
    ap.add_argument("--work", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--etcd", type=Path)
    ap.add_argument("--reps", type=int, default=21)
    a = ap.parse_args()
    inventory = a.dataset == "inventory"
    work = a.work or (DEFAULT.with_name("ietf-inventory-v1") if inventory else DEFAULT)
    archive = t.FIX / ("inventory.json" if inventory else "archive.json")
    keys = {m: work / ("keys-" + m) for m in METHODS[:2]} if inventory else KEYS
    capacity = 32 if inventory else 256
    output = OUT.with_name("ietf-review-inventory-v1.json") if inventory else OUT
    if a.phase == "issue":
        issue(work, archive)
    elif a.phase == "prepare":
        prepare(work, archive, keys, capacity)
    else:
        if not a.etcd or a.reps < 1:
            ap.error("bench needs --etcd and positive --reps")
        benchmark(work, a.etcd, a.reps, archive, keys, capacity, a.output or output)
