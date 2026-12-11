"""Fresh three-arm, two-client cold experiment with the same live availability service."""

import argparse
from pathlib import Path
import tempfile

import benchmark_role_density as bench
import benchmark_quorum_board as board
from paired_clients_cold import cold_case

p = bench.p

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("etcd", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--work", type=Path, default=bench.WORK)
    args = parser.parse_args()
    reports = []
    with tempfile.TemporaryDirectory() as tmp, board.local_cluster(
        args.etcd, Path(tmp)
    ) as (nodes, _):
        for j, name in enumerate(p.CASES):
            fix = bench.FIX / name
            source = p.invoke(
                "check",
                p.source(name) / "receiver",
                p.KEYS,
                fix / "record.json",
                fix / "certificate",
            )
            methods = ["multi-batch", "index", "scan"]
            for arm in methods[j:] + methods[:j]:
                trial = cold_case(
                    args.work,
                    name,
                    arm,
                    nodes,
                    index_keys=args.work / "keys256",
                    client_roles={"A": 8, "B": 1},
                    known=source,
                )
                reports.append(trial)
                p.dump(
                    args.out,
                    dict(
                        cases=reports,
                        binary_sha256=p.sha(p.BINARY.read_bytes()),
                        etcd_sha256=p.sha(args.etcd.read_bytes()),
                    ),
                )
                print(
                    name,
                    arm,
                    round(
                        max(
                            c["first_ms"]
                            for c in trial["decisions"]["clients"].values()
                        )
                    ),
                    flush=True,
                )
