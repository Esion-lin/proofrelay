"""Time matched verifier processes on the public ProofRelay archives."""

import argparse
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_BINARY = ROOT / "target/release/proofrelay-converter-v15"
ENV = dict(os.environ, RAYON_NUM_THREADS="4")


def run_command(command):
    result = subprocess.run([str(x) for x in command], env=ENV, check=True,
                            stdout=subprocess.PIPE, text=True)
    return json.loads(result.stdout)


def client_commands(binary, case):
    directory = ROOT / "public/cases" / case["case"]
    keys = ROOT / "public/keys" / str(case["capacity"])
    record = directory / "record.json"
    certificate = directory / "certificate"
    wire = directory / "wire"
    n = case["events"]
    baseline = [directory / "replay-receiver", n, keys, record]
    return {
        "bridge": [binary, "bridge-verify", directory / "receiver", n, keys, record, certificate],
        "compact": [binary, "bridge-baseline-compact", *baseline, wire / "compact.bin"],
        "aggregate_replay": [binary, "bridge-baseline-aggregate", *baseline,
                             wire / "statements.bin", certificate / "aggregate.bin"],
    }


def measure(binary, case, repetitions):
    commands = client_commands(binary, case)
    methods = list(commands)
    samples = {method: [] for method in methods}
    expected = None
    for rep in range(repetitions):
        offset = rep % len(methods)
        for method in methods[offset:] + methods[:offset]:
            result = run_command(commands[method])
            output = (result["archive_root"], result["certified_view_root"])
            if expected is None:
                expected = output
            if output != expected:
                raise ValueError(f"{case['case']}: {method} returned a different archive or view")
            samples[method].append(result)
    return dict(**case, clients=samples,
                medians_ms={method: median(x["total_verify_ms"] for x in rows)
                            for method, rows in samples.items()},
                bytes={method: rows[0]["certificate_bytes"] for method, rows in samples.items()})


def main():
    cases = json.loads((ROOT / "public/index.json").read_bytes())["cases"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=[case["case"] for case in cases])
    parser.add_argument("--repetitions", type=int, default=15)
    parser.add_argument("--binary", type=Path, default=DEFAULT_BINARY)
    parser.add_argument("--output", type=Path, help="new JSON file for raw samples and medians")
    args = parser.parse_args()
    if args.repetitions < 1:
        parser.error("--repetitions must be positive")
    if args.output and args.output.exists():
        parser.error("--output must name a new file")
    binary = args.binary.resolve()
    if not binary.is_file():
        parser.error("build the verifier with python3 build_public.py first")
    rows = []
    for case in cases:
        if not args.case or case["case"] == args.case:
            row = measure(binary, case, args.repetitions)
            print(case["case"], json.dumps(row["medians_ms"]), flush=True)
            rows.append(row)
    summary = {}
    for tasks in sorted({row["tasks"] for row in rows}):
        group = [row for row in rows if row["tasks"] == tasks]
        summary[tasks] = {m: median(r["medians_ms"][m] for r in group) for m in group[0]["clients"]}
    print("Median of per-workflow medians (ms)", json.dumps(summary))
    if args.output:
        with args.output.open("x") as file:
            json.dump(dict(binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                           rayon_threads=4, repetitions=args.repetitions, cases=rows,
                           medians_by_task_count_ms=summary), file, indent=2)
            file.write("\n")


if __name__ == "__main__":
    main()
