"""Single 191-slot negative control on an isolated three-member board."""

import argparse
import tempfile
from pathlib import Path
import shutil

import benchmark_paired_clients as pair
import benchmark_quorum_board as board


def prepare(dest):
    dest.mkdir(parents=True, exist_ok=False)
    name = pair.CASES[-1]
    case = pair.source(name)
    archive = dest / "archive"
    shutil.copytree(case / "archive", archive)
    n = pair.read(archive / "expected.json")["steps"]
    roles = pair.role_map(archive, n)
    slot = roles.index(3)
    target = archive / "packets" / f"event-{slot}.json"
    packet = pair.read(target)
    packet["proof"] = pair.read(archive / "packets" / "event-0.json")["proof"]
    pair.dump(target, packet)
    record = dest / "record.json"
    cert = dest / "certificate"
    issuer = pair.ROOT / "runs/large-agents" / name / "issuer-private"
    pair.invoke("capture", archive, n, pair.KEYS, issuer, record)
    pair.invoke("prove", archive, n, pair.KEYS, cert)
    source = pair.invoke("check", case / "receiver", pair.KEYS, record, cert)
    assert source["state"] == "source-only"
    pair.dump(
        dest / "control.json",
        dict(name=name, n=n, slot=slot, cid=source["checkpoint_id"], role=roles[slot]),
    )


def measure(dest, etcd, out):
    d = pair.read(dest / "control.json")
    n = d["n"]
    case = pair.source(d["name"])
    recv = case / "receiver"
    prefix = pair.case_slot(case)
    archive = dest / "archive"
    rec = dest / "record.json"
    cert = dest / "certificate"
    files = [archive / "packets" / f"event-{i}.json" for i in range(n)]
    with tempfile.TemporaryDirectory() as directory, board.local_cluster(
        etcd, Path(directory)
    ) as (nodes, processes):
        local = Path(directory) / "monitor"
        reg = pair.publication(
            nodes, prefix, d["cid"], board.packet_publication(rec, cert, files)
        )
        board.stop(processes[2])
        download, _ = pair.exact(nodes[1], prefix + "archive")
        pair.consume_publication(recv, local, download)
        monitor = pair.invoke(
            "full-check",
            local,
            pair.KEYS,
            local / "record.json",
            local / "cert",
            reject=True,
        )
        assert f"invalid native slot {d['slot']}" in monitor["reason"]
        opening = local / "objection"
        build = pair.invoke("open", local, n, 256, d["slot"], opening)
        judge = pair.invoke("judge", local, pair.KEYS, local / "record.json", opening)
        assert not judge["native_valid"] and judge["index"] == d["slot"]
        ack, publish_ms = pair.timed(
            board.create, nodes[1], prefix + f"events/{d['slot']}", opening.read_bytes()
        )
        assert ack.get("succeeded")
        revision = int(ack["header"]["revision"])
        assert reg < revision <= reg + 3
        for i in range(3):
            assert board.create(nodes[0], prefix + f"tick/{i}", b"1").get("succeeded")
        a = {}
        for j, (who, role) in enumerate(pair.ROLES.items()):
            pol = local / f"{who}.policy"
            hist = local / f"{who}.history"
            wire = local / f"{who}.opening"
            pair.dump(pol, dict(start=reg, window=3, eager_roles=[role]))
            pair.dump(hist, pair.history_at(nodes[j], prefix, d["cid"]))
            pair.invoke("multi-export", local, n, 256, pol, wire)
            r = pair.invoke("multi", recv, pair.KEYS, rec, cert, pol, hist, wire)
            assert (
                not r["execution_authorized"]
                and r["state"] == "refuted"
                and r["covered_required"] == r["required_slots"]
            )
            a[who] = r
        badwire = local / "bad-compact"
        pair.make_wire(local, n, badwire)
        replay = pair.invoke(
            "compact-replay",
            case / "replay-receiver",
            pair.KEYS,
            rec,
            badwire,
            reject=True,
        )
        pair.dump(
            out,
            dict(
                **d,
                monitor=monitor,
                build=build,
                judge=judge,
                challenge_post_ms=publish_ms,
                opening_bytes=opening.stat().st_size,
                registration=reg,
                challenge_revision=revision,
                clients=a,
                full=replay,
                live_members=2,
            ),
        )
        print("refuted by both clients", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sp = p.add_subparsers(dest="cmd", required=True)
    a = sp.add_parser("prepare")
    a.add_argument("work", type=Path)
    a = sp.add_parser("measure")
    a.add_argument("work", type=Path)
    a.add_argument("etcd", type=Path)
    a.add_argument("out", type=Path)
    a = p.parse_args()
    if a.cmd == "prepare":
        prepare(a.work)
    else:
        measure(a.work, a.etcd, a.out)
