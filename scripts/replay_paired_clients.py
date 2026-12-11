"""Verify the exported two-client decisions using only public inputs and issued evidence."""

import argparse
from pathlib import Path
import shutil

import benchmark_paired_clients as p

FIXTURE = p.ROOT / "fixtures/paired-clients-v1"


def export(work):
    FIXTURE.mkdir(exist_ok=False)
    for name in p.CASES:
        src = work / name
        dest = FIXTURE / name
        dest.mkdir()
        shutil.copytree(src / "certificate", dest / "certificate")
        shutil.copyfile(src / "record.json", dest / "record.json")
        srcs = [d for d in src.glob("trial-*") if (d / "client-B/history").exists()]
        assert len(srcs) == 1
        for who in p.ROLES:
            c = srcs[0] / ("client-" + who)
            d = dest / who
            d.mkdir()
            for f in (
                "history",
                "policy.json.window",
                "selection",
                "subset",
                "sidecar",
            ):
                shutil.copyfile(c / f, d / f)
        p.dump(
            dest / "manifest.json",
            dict(
                proof_sha256=p.sha((dest / "certificate/source.bin").read_bytes()),
                root=p.read(src / "record.json")["root"],
                checkpoint_id=p.read(src / "preparation.json")["check"][
                    "checkpoint_id"
                ],
            ),
        )
    name = p.CASES[-1]
    root = work / name
    arc = p.source(name) / "archive"
    n = p.read(arc / "expected.json")["steps"]
    roles = p.role_map(arc, n)
    slots = [i for i, r in enumerate(roles) if r == p.ROLES["B"]]
    [retry] = [
        i
        for i in slots
        if int.from_bytes(
            bytes.fromhex(p.read(arc / "packets" / f"event-{i}.json")["public"][0]),
            "little",
        )
        == 1
    ]
    (FIXTURE / name / "B/subset-without-retry").write_bytes(
        p.joint_opening(root / "index", [i for i in slots if i != retry])
    )
    p.dump(FIXTURE / name / "B/retry.json", dict(index=retry))


def replay():
    tests = {}
    for name in p.CASES:
        case = p.source(name)
        recv = case / "replay-receiver"
        dest = FIXTURE / name
        rec = dest / "record.json"
        cert = dest / "certificate"
        m = p.read(dest / "manifest.json")
        assert p.sha((cert / "source.bin").read_bytes()) == m["proof_sha256"]
        full = p.invoke("compact-replay", recv, p.KEYS, rec, case / "wire/compact.bin")
        tests[name] = {}
        for who in p.ROLES:
            d = dest / who
            args = [recv, p.KEYS, rec, cert, d / "policy.json.window", d / "history"]
            assert p.read(d / "history")["checkpoint_id"] == m["checkpoint_id"]
            yes = p.invoke("multi", *args, d / "selection")
            miss = p.invoke("multi", *args, d / "subset")
            scan = p.invoke(
                "compact-policy",
                recv,
                p.KEYS,
                rec,
                d / "policy.json.window",
                d / "history",
                case / "wire/statements.bin",
                d / "sidecar",
            )
            assert (
                yes["root"] == scan["root"] == full["root"] == m["root"]
                and yes["view"] == scan["view"] == full["view"]
            )
            assert (
                yes["execution_authorized"]
                and full["execution_authorized"]
                and scan["execution_authorized"]
                and miss["state"] == "pending"
                and miss["covered_required"] + 1 == miss["required_slots"]
            )
            if (d / "subset-without-retry").exists():
                retry = p.invoke("multi", *args, d / "subset-without-retry")
                assert (
                    retry["state"] == "pending"
                    and retry["covered_required"] == 8
                    and retry["required_slots"] == 9
                )
                tests[name]["retry_excluded"] = dict(
                    slot=p.read(d / "retry.json")["index"],
                    verdict=retry["state"],
                    covered=retry["covered_required"],
                    required=retry["required_slots"],
                )
            tests[name][who] = dict(
                complete=yes["state"],
                omission=miss["state"],
                scan=scan["state"],
                full=full["state"],
                proof_sha256=m["proof_sha256"],
            )
    return tests


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--export", type=Path)
    a.add_argument("--results", type=Path)
    a = a.parse_args()
    if a.export:
        export(a.export)
    result = replay()
    if a.results:
        p.dump(a.results, result)
    print(result)
