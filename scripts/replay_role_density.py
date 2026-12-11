"""Reconstruct source-authenticated lists using retained public inputs; no proving keys needed."""

import argparse
from pathlib import Path
import shutil
import tempfile
import benchmark_role_density as bench

p = bench.p
FIXTURE = p.ROOT / "fixtures/role-density-v1"


def export(work, target=FIXTURE):
    target.mkdir()
    keys = target / "keys"
    keys.mkdir()
    for f in ("manifest.json", "source.vk"):
        shutil.copyfile(work / "keys256" / f, keys / f)
    for name in p.CASES:
        dest = target / name
        dest.mkdir()
        for m in ("relay", "index"):
            shutil.copytree(work / name / m, dest / m)


def replay(fixture=FIXTURE):
    output = {}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for idx, name in enumerate(p.CASES):
            case = p.source(name)
            fix = bench.FIX / name
            n = p.read(case / "receiver/expected.json")["steps"]
            arc = case / "archive"
            recv = case / "replay-receiver"
            d = tmp / name
            d.mkdir()
            base = fixture / name
            material = p.invoke("index-material", arc, n, 256, d / "lists")
            lists = [(d / "lists" / f"{i}.bin").read_bytes() for i in range(16)]
            heads = (d / "lists/heads.bin").read_bytes()
            assert (base / "index/directory.bin").read_bytes().hex() == material[
                "directory"
            ]
            p.invoke("open-all", arc, n, 256, d / "paths")
            ref = p.read(fix / "manifest.json")
            assert material["root"] == ref["root"]
            verify = lambda w, cert, pol, h, reject=False: p.invoke(
                "index-decision",
                recv,
                fixture / "keys",
                fix / "record.json",
                cert,
                pol,
                h,
                w,
                reject=reject,
            )
            h = fix / "A/history"
            pol = fix / "A/policy.json.window"
            cert = base / "index"
            role = 2
            slots = [i for i, r in enumerate(p.role_map(arc, n)) if r == role]
            wire = d / "data"

            def indexed(selected):
                return bench.served_index(lists, heads, selected)

            wire.write_bytes(indexed([role]))
            honest = verify(wire, cert, pol, h)
            assert (
                honest["state"] == "final-monitored" and honest["root"] == ref["root"]
            )
            early = p.read(h)
            early["tip"] = early["registered_at"]
            p.dump(d / "early", early)
            assert verify(wire, cert, pol, d / "early")["state"] == "pending"
            # A complete authenticated local sub-list can be delivered as an ordinary packet multiproof.
            partial = indexed([]) + p.joint_opening(d / "paths", slots[:-1])
            wire.write_bytes(partial)
            incomplete = verify(wire, cert, pol, h)
            assert (
                incomplete["state"] == "pending"
                and incomplete["covered_required"] == len(slots) - 1
            )
            hplus = p.read(h)
            hplus["events"] = [
                dict(
                    height=hplus["registered_at"] + 1,
                    opening=(d / "paths" / f"{slots[-1]}.bin").read_bytes().hex(),
                )
            ]
            p.dump(d / "positive", hplus)
            assert verify(wire, cert, pol, d / "positive")["state"] == "final-monitored"
            # Check tuple order, withholding presented as a complete group, and the unopened head.
            data = indexed([role])
            offset = 2 + 32 * sum(bool(lists[i]) for i in range(role))
            width = 964
            mutations = {
                "omission": data[:offset] + data[offset + width :],
                "reordered": data[:offset]
                + data[offset + width : offset + 2 * width]
                + data[offset : offset + width]
                + data[offset + 2 * width :],
                "nonselected_head": data[:2] + bytes([data[2] ^ 1]) + data[3:],
                "proof_digest": data[: offset + 963]
                + bytes([data[offset + 963] ^ 1])
                + data[offset + 964 :],
            }
            results = {}
            for key, bad in mutations.items():
                wire.write_bytes(bad)
                results[key] = verify(wire, cert, pol, h, True)["rejected"]
            wire.write_bytes(data)
            foreign = fixture / p.CASES[(idx + 1) % 3] / "index"
            results["foreign_source"] = verify(wire, foreign, pol, h, True)["rejected"]
            altered = d / "altered"
            shutil.copytree(cert, altered)
            (altered / "directory.bin").write_bytes(
                (foreign / "directory.bin").read_bytes()
            )
            results["directory_input"] = verify(wire, altered, pol, h, True)["rejected"]
            joint = d / "joint"
            joint.write_bytes(p.joint_opening(d / "paths", slots))
            relay = p.invoke(
                "multi-batch",
                recv,
                p.KEYS,
                fix / "record.json",
                base / "relay",
                pol,
                h,
                joint,
            )
            assert relay["view"] == honest["view"] and relay["state"] == honest["state"]
            output[name] = dict(
                complete=honest["state"],
                partial=incomplete["state"],
                checked_partial=incomplete["covered_required"],
                required=incomplete["required_slots"],
                early="pending",
                completed_by_board=True,
                rejections=results,
            )
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-from", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.export_from:
        export(args.export_from)
    checks = replay()
    if args.out:
        p.dump(args.out, checks)
    print(checks)
