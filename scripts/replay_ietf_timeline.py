"""Export public verifier material, or check tickets, manifest binding and all six decisions per dataset offline."""

import argparse
import hashlib
import shutil
import tempfile
from pathlib import Path
import benchmark_ietf_timeline as bench
import benchmark_paired_clients as p
import ietf_timeline as t

BASE = p.ROOT / "fixtures/ietf-timeline-v1"


def export(work, folder, keys):
    folder.mkdir(parents=True, exist_ok=True)
    for f in ("record.json", "compact.bin", "statements.bin"):
        shutil.copyfile(work / f, folder / f)
    shutil.copyfile(work / "issued/task-manifest.json", folder / "task-manifest.json")
    for f in ("receiver", "relay", "index", "decisions"):
        shutil.copytree(work / f, folder / f, dirs_exist_ok=True)
    for m, path in keys.items():
        k = folder / ("keys-" + m)
        k.mkdir(exist_ok=True)
        for f in ("manifest.json", "source.vk"):
            shutil.copyfile(path / f, k / f)


def verify(folder, archive, raw):
    records = p.read(archive)
    tasks = t.archive_tasks(archive)
    teams = sorted({t.role(e) for e in records["events"]})
    manifest = p.read(folder / "task-manifest.json")
    assert manifest["tasks"] == tasks and manifest["archive_sha256"] == p.sha(
        archive.read_bytes()
    )
    import json

    canon = json.dumps(
        manifest, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode()
    nonce = (
        hashlib.sha256(b"ProofRelay/task-manifest/v1\0" + canon).digest()[:31] + b"\0"
    ).hex()
    recv = folder / "receiver"
    assert p.read(recv / "expected.json")["program_nonce"] == nonce
    rec = folder / "record.json"
    assert p.sha((folder / "compact.bin").read_bytes()) == raw["compact_sha256"]
    for method, digest in raw["proof_sha256"].items():
        assert p.sha((folder / method / "source.bin").read_bytes()) == digest
    assert p.sha(archive.read_bytes()) == raw["docket_sha256"]
    root = p.read(rec)["root"]
    full = p.invoke(
        "compact-replay", recv, folder / "keys-relay", rec, folder / "compact.bin"
    )
    assert (
        full["execution_authorized"]
        and full["root"] == root == raw["preparation"]["root"]
    )
    tickets = p.read(t.FIX / "requests.json")
    for q in tickets:
        assert q["seconds_from_publication"] == int(
            (
                t.stamp(q["request"]["time"]) - t.stamp(records["publication"]["time"])
            ).total_seconds()
        )
        assert q["assignment"]["reviewed_rev"] == "09"
    assert [q["seconds_from_publication"] > 0 for q in tickets] == [True, True, False]
    assert (
        tickets[0]["request"]["requested_by"] != tickets[1]["request"]["requested_by"]
    )
    with tempfile.TemporaryDirectory() as tmp:
        for q in tickets[:2]:
            d = folder / "decisions" / str(q["ticket"])
            policy = p.read(d / "policy")
            assert policy["eager_roles"] == [teams.index(q["team"]) + 1]
            slots = sum(t.role(r) == q["team"] for r in records["events"])
            for m in bench.METHODS:
                if m == "scan":
                    args = [
                        "compact-policy",
                        recv,
                        folder / "keys-relay",
                        rec,
                        d / "policy",
                        d / "history",
                        folder / "statements.bin",
                    ]
                else:
                    args = [
                        "multi-batch" if m == "relay" else "index-decision",
                        recv,
                        folder / ("keys-" + m),
                        rec,
                        folder / m,
                        d / "policy",
                        d / "history",
                    ]
                val = p.invoke(*args, d / m)
                assert (
                    val["state"] == "final-monitored"
                    and val["covered_required"] == val["required_slots"] == slots
                )
                assert (
                    val["root"] == root
                    and val["view"] == full["view"] == raw["preparation"]["view"]
                )
                bad = Path(tmp) / "truncated"
                bad.write_bytes((d / m).read_bytes()[:-1])
                assert p.invoke(*args, bad, reject=True)["rejected"]
    print(folder.name, "6 decisions verified; 6 truncated deliveries rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--export", action="store_true")
    a = parser.parse_args()
    for name in ("inventory", "lifecycle"):
        small = name == "inventory"
        work = bench.DEFAULT.with_name("ietf-inventory-v1") if small else bench.DEFAULT
        keys = (
            {m: work / ("keys-" + m) for m in bench.METHODS[:2]}
            if small
            else bench.KEYS
        )
        archive = t.FIX / ("inventory.json" if small else "archive.json")
        raw = p.read(
            bench.OUT.with_name("ietf-review-inventory-v1.json") if small else bench.OUT
        )
        folder = BASE / name
        if a.export:
            export(work, folder, keys)
        verify(folder, archive, raw)
