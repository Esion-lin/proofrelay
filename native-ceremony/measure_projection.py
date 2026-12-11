"""Measure the common archive acquisition step from an already downloaded file."""

import argparse
import json
import sys
import tempfile
from pathlib import Path

from benchmark import HERE, timed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    rows = []
    with tempfile.TemporaryDirectory() as folder:
        for rep in range(5):
            for clients in ((1, 2) if rep % 2 == 0 else (2, 1)):
                commands = [
                    [
                        sys.executable,
                        str(HERE / "project.py"),
                        str(args.archive),
                        str(Path(folder) / str(i)),
                    ]
                    for i in range(clients)
                ]
                wall, cpu = timed(commands)
                for i in range(clients):
                    path = Path(folder) / str(i)
                    for expected in (HERE / "fixtures").iterdir():
                        if (path / expected.name).read_bytes() != expected.read_bytes():
                            raise RuntimeError("projection differs from release")
                rows.append(dict(rep=rep, clients=clients, wall_ms=wall, cpu_ms=cpu))
    (HERE / "results/projection.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
