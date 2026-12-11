"""Continuous policy-blind clock from available signed packets to a monitored ready service."""

import argparse
import hashlib
import tempfile
from pathlib import Path
import benchmark_ietf_timeline as b
import benchmark_paired_clients as p
import ietf_timeline as t


def run(w, keys, capacity, method, nodes, tmp):
    arc = w / "issued/bundle"
    prep = p.read(w / "preparation.json")
    n = prep["n"]
    cid = prep["checkpoint"]
    prefix = "/cold/" + method + p.case_slot(w)
    checkpoint = tmp / "capture"
    start = b.CLOCK()
    captured = p.invoke(
        "capture", arc, n, keys["relay"], w / "issued/issuer-private", checkpoint
    )
    rows = p.compact_rows(arc, n)
    wire = b"".join(rows)
    roles = p.role_map(arc, n)
    assert len(roles) == n and captured["root"] == prep["root"]
    if method == "scan":
        (tmp / "statements").write_bytes(b"".join(r[:-128] for r in rows))
        digests = [hashlib.sha256(r[-128:]).digest() for r in rows]
        assert len(digests) == n
        proof_ms = None
    else:
        op = "prove" if method == "relay" else "index-prove"
        proof = p.invoke(op, arc, n, keys[method], tmp / "cert")
        proof_ms = b.ms(start)
        assert proof["view_root"] == prep["view"]
        p.invoke(
            "open-all" if method == "relay" else "index-material",
            arc,
            n,
            capacity,
            tmp / "material",
        )
    reg = p.publication(nodes, prefix, cid, wire)
    data, rev = p.exact(nodes[2], prefix + "archive")
    assert data == wire and rev == reg
    (tmp / "wire").write_bytes(data)
    mon = p.invoke(
        "compact-replay", w / "receiver", keys["relay"], checkpoint, tmp / "wire"
    )
    assert (
        mon["root"] == captured["root"]
        and mon["execution_authorized"]
        and mon["view"] == prep["view"]
    )
    for i in range(3):
        assert p.board.create(nodes[0], prefix + f"tick/{i}", b"1")["succeeded"]
    history = p.history_at(nodes[1], prefix, cid)
    assert history["tip"] >= reg + 3 and not history["events"]
    return dict(
        from_packets_to_ready_ms=b.ms(start),
        from_packets_to_proof_ms=proof_ms,
        root=mon["root"],
        view=mon["view"],
        history=history,
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--etcd", type=Path, required=True)
    a.add_argument(
        "--inventory-work", type=Path, default=b.DEFAULT.with_name("ietf-inventory-v1")
    )
    a.add_argument("--lifecycle-work", type=Path, default=b.DEFAULT)
    a.add_argument(
        "--output", type=Path, default=t.ROOT / "results/ietf-cold-timeline-v1.json"
    )
    args = a.parse_args()
    report = {}
    with tempfile.TemporaryDirectory() as tmp, p.board.local_cluster(
        args.etcd, Path(tmp)
    ) as (nodes, _):
        for small in (True, False):
            w = args.inventory_work if small else args.lifecycle_work
            keys = {m: w / ("keys-" + m) for m in b.METHODS[:2]} if small else b.KEYS
            name = "inventory" if small else "lifecycle"
            report[name] = {}
            for m in (
                ("relay", "scan", "index") if small else ("index", "scan", "relay")
            ):
                with tempfile.TemporaryDirectory() as folder:
                    report[name][m] = run(
                        w, keys, 32 if small else 256, m, nodes, Path(folder)
                    )
                print(name, m, report[name][m]["from_packets_to_ready_ms"], flush=True)
    args.output.write_bytes(t.encode(report))
