"""Replay the recorded 191-slot objection against a genuine new index certificate."""

import argparse
from pathlib import Path
import shutil
import tempfile

import benchmark_role_density as bench

p = bench.p
FIXTURE = p.ROOT / "fixtures/role-density-v1"


def run(fixture, issue_keys=None):
    name = p.CASES[-1]
    case = p.source(name)
    recv = case / "replay-receiver"
    challenge = p.read(p.ROOT / "results/paired-challenge-nov26.json")
    slot = challenge["slot"]
    retained = fixture / "fault"
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        arc = d / "archive"
        shutil.copytree(case / "archive", arc)
        row = p.read(arc / "packets" / f"event-{slot}.json")
        row["proof"] = p.read(arc / "packets/event-0.json")["proof"]
        p.dump(arc / "packets" / f"event-{slot}.json", row)
        if issue_keys:
            retained.mkdir()
            # Reuse the exact already-captured checkpoint, supplied by --record.
            shutil.copyfile(issue_keys[1], retained / "record.json")
            p.invoke("index-prove", arc, 191, issue_keys[0], retained / "index")
        p.invoke("index-material", arc, 191, 256, d / "lists")
        p.invoke("open", arc, 191, 256, slot, d / "objection")
        opening = (d / "objection").read_bytes()
        history = dict(
            checkpoint_id=challenge["cid"],
            registered_at=challenge["registration"],
            tip=challenge["registration"] + 3,
            events=[
                dict(height=challenge["challenge_revision"], opening=opening.hex())
            ],
        )
        p.dump(d / "history", history)
        lists = [(d / "lists" / f"{i}.bin").read_bytes() for i in range(16)]
        heads = (d / "lists/heads.bin").read_bytes()
        results = {}
        for who, r in p.ROLES.items():
            p.dump(
                d / "policy",
                dict(start=history["registered_at"], window=3, eager_roles=[r]),
            )
            (d / "wire").write_bytes(bench.served_index(lists, heads, [r]))
            res = p.invoke(
                "index-decision",
                recv,
                fixture / "keys",
                retained / "record.json",
                retained / "index",
                d / "policy",
                d / "history",
                d / "wire",
            )
            assert (
                res["state"] == "refuted"
                and res["covered_required"] == res["required_slots"]
            )
            assert res["root"] == challenge["clients"][who]["root"]
            results[who] = res
        return results


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--record", type=Path)
    a.add_argument("--proving-keys", type=Path)
    a.add_argument("--out", type=Path)
    args = a.parse_args()
    if bool(args.record) != bool(args.proving_keys):
        a.error("supply both issuance arguments")
    val = run(FIXTURE, (args.proving_keys, args.record) if args.record else None)
    if args.out:
        p.dump(args.out, val)
    print(val)
