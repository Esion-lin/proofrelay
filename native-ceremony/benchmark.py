"""Measure cold preparation and separate clients. Requires POSIX wait4."""

import argparse
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def timed(commands):
    start = time.perf_counter_ns()
    processes = [subprocess.Popen(command) for command in commands]
    cpu = 0
    for process in processes:
        _, status, used = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        if process.returncode:
            raise RuntimeError(f"{process.args[1]} failed")
        cpu += used.ru_utime + used.ru_stime
    return (time.perf_counter_ns() - start) / 1e6, cpu * 1000


def controls(binary, w, folder, key, pub):
    data = (HERE / "fixtures" / w["file"]).read_bytes()
    sig, temp = folder / "receipt", folder / "mutated"
    correct = [binary, "issue", w["sha256"], HERE / "fixtures" / w["file"], key, sig]
    subprocess.run(correct, check=True)

    def decision(mode, pin, path, *extra):
        return (
            subprocess.run(
                [binary, mode, pin, path, *extra], capture_output=True
            ).returncode
            == 0
        )

    def swap(offset, size, delta):
        b = bytearray(data)
        a = offset
        c = a + delta
        b[a : a + size], b[c : c + size] = b[c : c + size], b[a : a + size]
        return b

    start = 240
    track = start + 85
    variants = {
        "change-account": swap(start, 20, 853),
        "swap-receipts": swap(track + 144, 48, 192),
        "swap-updates": swap(track, 48, 192),
        "reorder-rows": swap(start, 853, 853),
        "truncate": data[:-853],
        "wrong-initial": swap(48, 48, 48),
        "invalid-group": data[:track] + bytes(48) + data[track + 48 :],
    }
    verdicts = {}
    for name, bad in variants.items():
        temp.write_bytes(bad)
        pin = hashlib.sha256(bad).hexdigest()
        verdicts[name] = {
            method: decision(method, pin, temp)
            for method in ("individual", "grouped", "replay", "fused")
        }
        verdicts[name]["honest-issue"] = decision(
            "issue", pin, temp, key, folder / "bad-verdict"
        )
        verdicts[name]["original-verdict-new-claim"] = decision("direct", pin, sig, pub)
        verdicts[name]["wrong-bytes-original-pin"] = decision(
            "fused", w["sha256"], temp
        )
    # Delegation counterfactual: a granted signer can endorse a false statement.
    # This helper lives only in the unit test; the production issuer always verifies.
    if any(any(out.values()) for out in verdicts.values()):
        raise AssertionError(verdicts)
    return verdicts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--repeats", type=int, default=7)
    args = parser.parse_args()
    binary = args.binary.resolve()
    manifest = json.loads((HERE / "fixtures/manifest.json").read_text())
    windows = manifest["windows"]
    trials = []
    target = HERE / "results"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        key, pub, receipt = folder / "key", folder / "pub", folder / "sig"
        subprocess.run([binary, "keygen", key, pub], check=True)
        for w in windows:
            subprocess.run(
                [binary, "individual", w["sha256"], HERE / "fixtures" / w["file"]],
                check=True,
            )
        negative = controls(binary, windows[0], folder, key, pub)
        for rep in range(args.repeats):
            for j in range(len(windows)):
                w = windows[(j + rep) % len(windows)]
                pin = w["sha256"]
                path = HERE / "fixtures" / w["file"]
                modes = ["direct", "grouped", "replay", "fused"]
                k = (rep + j) % len(modes)
                for method in modes[k:] + modes[:k]:
                    prepare = (0, 0)
                    client = [binary, method, pin, path]
                    if method == "direct":
                        prepare = timed([[binary, "issue", pin, path, key, receipt]])
                        client = [binary, method, pin, receipt, pub]
                    for fanout in ((1, 2) if rep % 2 == 0 else (2, 1)):
                        wall, cpu = timed([client] * fanout)
                        trials.append(
                            dict(
                                window=w["file"],
                                n=w["n"],
                                rep=rep,
                                method=method,
                                clients=fanout,
                                prep_ms=prepare[0],
                                prep_cpu_ms=prepare[1],
                                client_group_ms=wall,
                                client_group_cpu_ms=cpu,
                                total_ms=prepare[0] + wall,
                                total_cpu_ms=prepare[1] + cpu,
                                wire_per_client=(
                                    64 if method == "direct" else w["bytes"]
                                ),
                            )
                        )
    (target / "trials.json").write_text(
        json.dumps(
            dict(platform=platform.platform(), repetitions=args.repeats, trials=trials),
            indent=1,
        )
        + "\n"
    )
    (target / "controls.json").write_text(json.dumps(negative, indent=2) + "\n")
    summary = []
    for n in sorted({w["n"] for w in windows}):
        for method in ["direct", "grouped", "replay", "fused"]:
            for fanout in [1, 2]:
                rows = [
                    r
                    for r in trials
                    if (r["n"], r["method"], r["clients"]) == (n, method, fanout)
                ]
                by_window = {}
                for name in sorted({r["window"] for r in rows}):
                    samples = [r for r in rows if r["window"] == name]
                    by_window[name] = {
                        key: statistics.median(r[key] for r in samples)
                        for key in (
                            "total_ms",
                            "total_cpu_ms",
                            "client_group_ms",
                            "prep_ms",
                            "wire_per_client",
                        )
                    }
                medians = {
                    key: statistics.median(v[key] for v in by_window.values())
                    for key in next(iter(by_window.values()))
                }
                summary.append(
                    dict(
                        n=n,
                        method=method,
                        clients=fanout,
                        windows=by_window,
                        median=medians,
                    )
                )
                print(n, method, fanout, {k: round(v, 2) for k, v in medians.items()})
    (target / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
