"""Two independent verifier processes on the same signed archive and native role policies."""

import argparse
import base64
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile
from threading import Barrier
import shutil
import struct
import time

import benchmark_quorum_board as board

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "target/release/proofrelay-converter-v15"
KEYS = ROOT / "runs/role-finality-v1/keys256"
if not KEYS.is_dir():
    KEYS = ROOT / "public/role-keys/256"
CASES = ("tasks-64-balanced-rep-0", "tasks-64-ladder-rep-1", "tasks-64-balanced-rep-2")
ROLES = {"A": 2, "B": 1}
ENV = dict(os.environ, RAYON_NUM_THREADS="4")


def dump(path, data):
    path.write_bytes(board.compact(data))


def read(path):
    return json.loads(path.read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def timed(fn, *args):
    start = time.perf_counter_ns()
    result = fn(*args)
    return result, (time.perf_counter_ns() - start) / 1e6


def invoke(*arguments, reject=False):
    cmd = [BINARY, "packet-finality", *map(str, arguments)]
    start = time.perf_counter_ns()
    with tempfile.TemporaryFile() as stream:
        child = subprocess.Popen(cmd, env=ENV, stdout=stream, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        stream.seek(0)
        output = stream.read()
    cpu = (usage.ru_utime + usage.ru_stime) * 1000
    wall = (time.perf_counter_ns() - start) / 1e6
    if reject:
        if not child.returncode:
            raise AssertionError("unexpected successful verification")
        return dict(rejected=True, reason=output.decode()[-200:], wall_ms=wall)
    if child.returncode:
        raise RuntimeError(f"{cmd[2]}: {output[-640:]}")
    return dict(json.loads(output), wall_ms=wall, cpu_ms=cpu)


def source(name):
    case = ROOT / "runs/benchmark" / name
    return case if case.is_dir() else ROOT / "public/cases" / name


def compact_rows(archive, n):
    rows = []
    for index in range(n):
        packet = read(archive / "packets" / f"event-{index}.json")
        x = [bytes.fromhex(value) for value in packet["public"]]
        num = lambda j: int.from_bytes(x[j], "little")
        fork = num(0) == 0 and num(7) == 1
        row = bytes([num(0) | (128 if fork else 0)]) + num(1).to_bytes(2, "little")
        if fork:
            row += bytes(num(j) for j in (12, 13, 14, 15, 16, 17, 21, 22))
        rows.append(
            row
            + b"".join(x[j] for j in (10, 11, 23, 24, 25))
            + bytes.fromhex(packet["proof"])
        )
    return rows


def make_wire(archive, n, path):
    path.write_bytes(b"".join(compact_rows(archive, n)))


def prepare(work):
    work.mkdir(parents=True, exist_ok=False)
    for name in CASES:
        case = source(name)
        dest = work / name
        dest.mkdir()
        arc = case / "archive"
        n = read(arc / "expected.json")["steps"]
        issuer = ROOT / "runs/large-agents" / name / "issuer-private"
        cap = invoke("capture", arc, n, KEYS, issuer, dest / "record.json")
        _, codec_ms = timed(make_wire, arc, n, dest / "compact.bin")
        assert (dest / "compact.bin").read_bytes() == (
            case / "wire/compact.bin"
        ).read_bytes()
        idx = invoke("open-all", arc, n, 256, dest / "index")
        proof = invoke("prove", arc, n, KEYS, dest / "certificate")
        check = invoke(
            "check", case / "receiver", KEYS, dest / "record.json", dest / "certificate"
        )
        assert not check["execution_authorized"] and check["view"] == proof["view_root"]
        report = dict(
            n=n,
            capture=cap,
            codec_ms=codec_ms,
            index=idx,
            prove=proof,
            check=check,
            proof_sha256=sha((dest / "certificate/source.bin").read_bytes()),
            compact_sha256=sha((dest / "compact.bin").read_bytes()),
        )
        dump(dest / "preparation.json", report)
        print("prepared", name, flush=True)


def joint_opening(directory, indices, capacity=256):
    """Use selected retained paths to encode the standard joint proof, including honest subsets."""
    if capacity < 1 or capacity & (capacity - 1):
        raise ValueError("Merkle capacity must be a power of two")
    depth = capacity.bit_length() - 1
    proof = {i: (directory / f"{i}.bin").read_bytes() for i in indices}
    body = bytearray()

    def emit(first, height, entries):
        if height == 0:
            [i] = entries
            assert i == first and len(proof[i]) == 4 + 960 + depth * 32
            body.extend(proof[i][4:964])
            return
        half = first + (1 << (height - 1))
        lower = [i for i in entries if i < half]
        upper = [i for i in entries if i >= half]
        offset = 964 + (height - 1) * 32
        for start, present, other in ((first, lower, upper), (half, upper, lower)):
            if present:
                emit(start, height - 1, present)
            else:
                body.extend(proof[other[0]][offset : offset + 32])

    emit(0, depth, indices)
    return (
        struct.pack("<I", len(indices))
        + b"".join(struct.pack("<I", i) for i in indices)
        + body
    )


def role_map(archive, n):
    return [
        int.from_bytes(
            bytes.fromhex(read(archive / "packets" / f"event-{i}.json")["public"][3]),
            "little",
        )
        for i in range(n)
    ]


def paired(names, callback):
    gate = Barrier(len(names))

    def one(name):
        gate.wait()
        return callback(name)

    start = time.perf_counter_ns()
    with ThreadPoolExecutor(max_workers=len(names)) as pool:
        outputs = dict(zip(names, pool.map(one, names)))
    return dict(clients=outputs, pair_ms=(time.perf_counter_ns() - start) / 1e6)


def exact(endpoint, key):
    response = board.post(
        endpoint,
        "/v3/kv/range",
        {"key": board.encode(key.encode()), "serializable": False},
    )
    [item] = response["kvs"]
    assert int(item["version"]) == 1
    return base64.b64decode(item["value"]), int(item["create_revision"])


def publication(nodes, prefix, checkpoint, payload):
    key = prefix + "checkpoint"
    archiv = prefix + "archive"
    txn = {
        "compare": [
            {
                "key": board.encode(x.encode()),
                "target": "VERSION",
                "version": "0",
                "result": "EQUAL",
            }
            for x in (key, archiv)
        ],
        "success": [
            {"request_put": {"key": board.encode(x.encode()), "value": board.encode(v)}}
            for x, v in ((key, checkpoint.encode()), (archiv, payload))
        ],
    }
    result = board.post(nodes[0], "/v3/kv/txn", txn)
    assert result.get("succeeded")
    return int(result["header"]["revision"])


def history_at(endpoint, prefix, check):
    value, registration = exact(endpoint, prefix + "checkpoint")
    assert value.decode() == check
    reply = board.read(endpoint, prefix + "events/")
    return dict(
        checkpoint_id=check,
        registered_at=registration,
        tip=int(reply["header"]["revision"]),
        events=[
            dict(
                height=int(e["create_revision"]),
                opening=base64.b64decode(e["value"]).hex(),
            )
            for e in sorted(
                reply.get("kvs", []), key=lambda e: int(e["create_revision"])
            )
        ],
    )


def case_slot(case):
    recv = case / "receiver"
    ident = bytes.fromhex(read(recv / "policy.json")["authority"])
    session = bytes.fromhex(read(recv / "expected.json")["session"])
    return "/paired/" + sha(b"ProofRelay/board/session-slot/v1" + ident + session) + "/"


def consume_publication(recv, dest, data):
    shutil.copytree(recv, dest)
    (dest / "packets").mkdir()
    (dest / "cert").mkdir()
    package = json.loads(data)
    for i, row in enumerate(package["packets"]):
        dump(dest / "packets" / f"event-{i}.json", row)
    for f, v in package["certificate"].items():
        (dest / "cert" / f).write_bytes(base64.b64decode(v))
    (dest / "record.json").write_bytes(base64.b64decode(package["record"]))


def measure_case(work, case_name, nodes, repetitions):
    case = source(case_name)
    arc = case / "archive"
    dest = work / case_name
    rec = dest / "record.json"
    cert = dest / "certificate"
    wire = dest / "compact.bin"
    prep = read(dest / "preparation.json")
    n = prep["n"]
    cid = prep["check"]["checkpoint_id"]
    prefix = case_slot(case)
    scratch = Path(tempfile.mkdtemp(prefix="trial-", dir=dest))
    clients = {who: scratch / ("client-" + who) for who in ROLES}
    for c in clients.values():
        shutil.copytree(case / "replay-receiver", c)
    roles, map_ms = timed(role_map, arc, n)
    common = rec.stat().st_size + sum(p.stat().st_size for p in cert.iterdir())
    roster = {
        who: [i for i, r in enumerate(roles) if r == role]
        for who, role in ROLES.items()
    }
    assert set(roster["A"]).isdisjoint(roster["B"])
    chunks = compact_rows(arc, n)
    stmts = dest / "statements.bin"
    stmts.write_bytes(b"".join(chunk[:-128] for chunk in chunks))
    assert stmts.read_bytes() == (case / "wire/statements.bin").read_bytes()
    issue = {}
    examples = {}
    for who, chosen in roster.items():
        c = clients[who]
        partial, issue[who] = timed(joint_opening, dest / "index", chosen)
        (c / "selection").write_bytes(partial)
        (c / "sidecar").write_bytes(
            b"".join(
                chunk[-128:] if i in chosen else hashlib.sha256(chunk[-128:]).digest()
                for i, chunk in enumerate(chunks)
            )
        )
        (c / "subset").write_bytes(joint_opening(dest / "index", chosen[:-1]))
        (c / "compact-missing").write_bytes(
            b"".join(chunk for i, chunk in enumerate(chunks) if i != chosen[-1])
        )
        examples[who] = dict(
            indices=chosen,
            omitted=chosen[-1],
            native_bytes=128 * len(chosen),
            joint_bytes=len(partial),
            sidecar_bytes=(c / "sidecar").stat().st_size,
        )
    packets = [arc / "packets" / f"event-{i}.json" for i in range(n)]
    payload, pack_ms = timed(board.packet_publication, rec, cert, packets)
    reg, pub_ms = timed(publication, nodes, prefix, cid, payload)

    def run_client(who, method, hist=None, selection=None):
        c = clients[who]
        if method == "full":
            return invoke("compact-replay", c, KEYS, rec, wire)
        pol = c / "policy.json.window"
        h = hist or c / "history"
        if method == "scan":
            return invoke("compact-policy", c, KEYS, rec, pol, h, stmts, c / "sidecar")
        return invoke("multi", c, KEYS, rec, cert, pol, h, selection or c / "selection")

    control = {}
    for j, who in enumerate(ROLES):
        c = clients[who]
        dump(
            c / "policy.json.window",
            dict(start=reg, window=3, eager_roles=[ROLES[who]]),
        )
        dump(c / "early", history_at(nodes[j], prefix, cid))
        early = run_client(who, "multi", c / "early")
        assert early["state"] == "pending" and early["required_slots"] == len(
            roster[who]
        )
        control[who] = {"before_close": early}
        exported = scratch / (who + "-rust-joint")
        invoke("multi-export", arc, n, 256, c / "policy.json.window", exported)
        assert exported.read_bytes() == (c / "selection").read_bytes()

    def monitor():
        (download, rev), fetch = timed(exact, nodes[2], prefix + "archive")
        assert rev == reg and download == payload
        local = scratch / "monitor"
        _, decode = timed(consume_publication, case / "receiver", local, download)
        result = invoke(
            "full-check", local, KEYS, local / "record.json", local / "cert"
        )
        assert (
            result["state"] == "final-eager"
            and result["checked_distinct"] == n
            and result["view"] == prep["check"]["view"]
        )
        return dict(fetch_ms=fetch, decode_ms=decode, verify=result)

    monitored, mon_wall = timed(monitor)

    def tick():
        for j in range(3):
            assert board.create(nodes[0], prefix + f"tick/{j}", b"1").get("succeeded")

    _, tick_ms = timed(tick)

    def fetch_history(who):
        h, elapsed = timed(history_at, nodes[list(ROLES).index(who)], prefix, cid)
        assert h["tip"] >= reg + 3 and not h["events"]
        dump(clients[who] / "history", h)
        return elapsed

    reads = paired(ROLES, fetch_history)
    for who in ROLES:
        c = clients[who]
        cnt = len(roster[who])
        sub = run_client(who, "multi", selection=c / "subset")
        assert (
            sub["state"] == "pending"
            and sub["covered_required"] == cnt - 1
            and sub["checked_distinct"] == cnt - 1
            and sub["required_slots"] == cnt
        )
        failed = invoke(
            "compact-replay", c, KEYS, rec, c / "compact-missing", reject=True
        )
        invalid = bytearray((c / "sidecar").read_bytes())
        invalid[-1] ^= 1
        (c / "bad-sidecar").write_bytes(invalid)
        scan_bad = invoke(
            "compact-policy",
            c,
            KEYS,
            rec,
            c / "policy.json.window",
            c / "history",
            stmts,
            c / "bad-sidecar",
            reject=True,
        )
        control[who].update(omitted=sub, full_missing=failed, invalid_scan=scan_bad)
    trials = []
    methods = ["full", "multi", "scan"]
    for rep in range(repetitions):
        j = rep % 3
        for method in methods[j:] + methods[:j]:
            order = list(ROLES) if rep % 2 == 0 else list(reversed(ROLES))
            trial = paired(order, lambda who: run_client(who, method))
            for who, val in trial["clients"].items():
                assert (
                    val["execution_authorized"]
                    and val["view"] == prep["check"]["view"]
                    and val["root"] == prep["capture"]["root"]
                )
                if method != "full":
                    assert val["state"] == "final-monitored" and val[
                        "covered_required"
                    ] == len(roster[who])
            trials.append(dict(rep=rep, method=method, **trial))
    traffic = {}
    record_bytes = rec.stat().st_size
    for who, c in clients.items():
        h = (c / "history").stat().st_size
        traffic[who] = dict(
            full=record_bytes + wire.stat().st_size,
            multi=common + h + (c / "selection").stat().st_size,
            scan=record_bytes
            + h
            + stmts.stat().st_size
            + (c / "sidecar").stat().st_size,
            history=h,
        )
    return dict(
        case=case_name,
        prepare=prep,
        roster=examples,
        opening_assembly_ms=issue,
        index_roles_ms=map_ms,
        core_bytes=common,
        record_bytes=record_bytes,
        per_client_bytes=traffic,
        publication_bytes=len(payload),
        pack_ms=pack_ms,
        publish_ms=pub_ms,
        monitor=monitored,
        monitor_stage_ms=mon_wall,
        ticks_ms=tick_ms,
        history_reads=reads,
        controls=control,
        trials=trials,
    )


def measure(work, etcd, repetitions, output):
    import platform

    results = {
        "roles": ROLES,
        "repetitions": repetitions,
        "binary_sha256": sha(BINARY.read_bytes()),
        "etcd_sha256": sha(etcd.read_bytes()),
        "platform": platform.platform(),
        "cases": [],
    }
    with tempfile.TemporaryDirectory() as tmp, board.local_cluster(etcd, Path(tmp)) as (
        nodes,
        _,
    ):
        for name in CASES:
            results["cases"].append(measure_case(work, name, nodes, repetitions))
            dump(output, results)
            print("measured", name, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="phase", required=True)
    prep = commands.add_parser("prepare")
    prep.add_argument("work", type=Path)
    run = commands.add_parser("measure")
    run.add_argument("work", type=Path)
    run.add_argument("etcd", type=Path)
    run.add_argument("output", type=Path)
    run.add_argument("--reps", type=int, default=7)
    args = parser.parse_args()
    if args.phase == "prepare":
        prepare(args.work.resolve())
    else:
        measure(
            args.work.resolve(), args.etcd.resolve(), args.reps, args.output.resolve()
        )
