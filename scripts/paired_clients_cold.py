"""Continuously timed local decisions starting from issued packets, with a compact availability log."""

import argparse
import hashlib
from pathlib import Path
import shutil
import tempfile
import time

import benchmark_paired_clients as p
import benchmark_quorum_board as board


def cold_case(
    work, name, method, nodes, *, index_keys=None, client_roles=None, known=None
):
    client_roles = p.ROLES if client_roles is None else client_roles
    case = p.source(name)
    arc = case / "archive"
    n = p.read(arc / "expected.json")["steps"]
    if known is None:
        known = p.read(work / name / "preparation.json")["check"]
    cid = known["checkpoint_id"]
    prefix = "/cold/" + method + p.case_slot(case)
    with tempfile.TemporaryDirectory(dir=work) as directory:
        out = Path(directory)
        rec = out / "record"
        cert = out / "certificate"
        wire = out / "compact"
        clients = {w: out / w for w in client_roles}
        for c in clients.values():
            shutil.copytree(case / "replay-receiver", c)
        monitor = out / "monitor"
        shutil.copytree(case / "replay-receiver", monitor)
        issuer = p.ROOT / "runs/large-agents" / name / "issuer-private"
        start = time.perf_counter_ns()
        elapsed = lambda: (time.perf_counter_ns() - start) / 1e6
        cap = p.invoke("capture", arc, n, p.KEYS, issuer, rec)
        chunks, codec = p.timed(p.compact_rows, arc, n)
        wire.write_bytes(b"".join(chunks))
        proof = None
        idx = None
        if method in ("multi", "multi-batch"):
            idx = p.invoke("open-all", arc, n, 256, out / "index")
            proof = p.invoke("prove", arc, n, p.KEYS, cert)
        elif method == "index":
            import benchmark_role_density as density

            idx = p.invoke("index-material", arc, n, 256, out / "lists")
            proof = p.invoke("index-prove", arc, n, index_keys, cert)
            lists = [(out / "lists" / f"{r}.bin").read_bytes() for r in range(16)]
            heads = (out / "lists/heads.bin").read_bytes()
        reg, pub = p.timed(p.publication, nodes, prefix, cid, wire.read_bytes())
        registration_at = elapsed()
        selected = {}
        if method != "full":
            # The clients' two policies enter after registration and, for multi, after proof issuance.
            roles = p.role_map(arc, n)
            for who, r in client_roles.items():
                c = clients[who]
                chosen = [i for i, v in enumerate(roles) if v == r]
                selected[who] = len(chosen)
                p.dump(c / "window", dict(start=reg, window=3, eager_roles=[r]))
                if method == "index":
                    (c / "opening").write_bytes(density.served_index(lists, heads, [r]))
                elif method in ("multi", "multi-batch"):
                    (c / "opening").write_bytes(p.joint_opening(out / "index", chosen))
                else:
                    (c / "side").write_bytes(
                        b"".join(
                            (
                                row[-128:]
                                if roles[i] == r
                                else hashlib.sha256(row[-128:]).digest()
                            )
                            for i, row in enumerate(chunks)
                        )
                    )
            if method == "scan":
                (out / "statements").write_bytes(b"".join(row[:-128] for row in chunks))
            downloaded, revision = p.exact(nodes[2], prefix + "archive")
            assert revision == reg
            (monitor / "compact").write_bytes(downloaded)
            fullmon = p.invoke(
                "compact-replay", monitor, p.KEYS, rec, monitor / "compact"
            )
            assert fullmon["execution_authorized"] and fullmon["view"] == known["view"]
            for i in range(3):
                assert board.create(nodes[0], prefix + f"tick/{i}", b"1").get(
                    "succeeded"
                )
        else:
            fullmon = None

        def client(who):
            c = clients[who]
            node = nodes[list(client_roles).index(who)]
            if method == "full":
                registered, height = p.exact(node, prefix + "checkpoint")
                assert height == reg and registered.decode() == cid
                verdict = p.invoke("compact-replay", c, p.KEYS, rec, wire)
            else:
                p.dump(c / "history", p.history_at(node, prefix, cid))
                if method in ("multi", "multi-batch", "index"):
                    verdict = p.invoke(
                        "index-decision" if method == "index" else method,
                        c,
                        index_keys if method == "index" else p.KEYS,
                        rec,
                        cert,
                        c / "window",
                        c / "history",
                        c / "opening",
                    )
                else:
                    verdict = p.invoke(
                        "compact-policy",
                        c,
                        p.KEYS,
                        rec,
                        c / "window",
                        c / "history",
                        out / "statements",
                        c / "side",
                    )
            finished = elapsed()
            assert (
                verdict["execution_authorized"]
                and verdict["root"] == cap["root"]
                and verdict["view"] == known["view"]
            )
            return dict(first_ms=finished, verifier=verdict)

        decisions = p.paired(client_roles, client)
        return dict(
            case=name,
            method=method,
            n=n,
            capture=cap,
            codec_ms=codec,
            index=idx,
            proof=proof,
            registration_clock_ms=registration_at,
            publish_ms=pub,
            replicated_compact_bytes=wire.stat().st_size,
            monitor=fullmon,
            selected=selected,
            decisions=decisions,
        )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("work", type=Path)
    a.add_argument("etcd", type=Path)
    a.add_argument("out", type=Path)
    a = a.parse_args()
    rows = []
    with tempfile.TemporaryDirectory() as td, board.local_cluster(a.etcd, Path(td)) as (
        nodes,
        _,
    ):
        for j, name in enumerate(p.CASES):
            methods = ["full", "multi", "scan"]
            for m in methods[j:] + methods[:j]:
                rows.append(cold_case(a.work, name, m, nodes))
                p.dump(
                    a.out,
                    dict(
                        cases=rows,
                        timing="continuous from before capture to each client decision; compact same-root availability log; local delivery; three controlled revisions after one independent monitor",
                    ),
                )
                print(
                    name,
                    m,
                    round(rows[-1]["decisions"]["clients"]["A"]["first_ms"], 2),
                    flush=True,
                )
