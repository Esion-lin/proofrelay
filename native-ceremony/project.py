"""Produce byte-identical contiguous handoff fixtures from the published EF archive."""

import argparse
import hashlib
import json
import struct
import time
from pathlib import Path

ORIGIN = "8ed1c73857e77ae98ea23e36cdcf828ccbf32b423fddc7480de658f9d116c848"
MAGIC = b"PRKZGA01"
SIZES = [4096, 8192, 16384, 32768]


def hexbytes(value, size):
    if not value.startswith("0x") or len(value) != 2 + size * 2:
        raise ValueError("unexpected archive encoding")
    return bytes.fromhex(value[2:])


def project(path, target):
    begin = time.perf_counter()
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != ORIGIN:
        raise ValueError("unrecognized transcript")
    archive = json.loads(data)
    ids, eth = archive["participantIds"], archive["participantEcdsaSignatures"]
    tracks = archive["transcripts"]
    assert [(t["numG1Powers"], t["numG2Powers"]) for t in tracks] == [
        (k, 65) for k in SIZES
    ]
    witnesses = [t["witness"] for t in tracks]
    assert len(eth) == len(ids) and all(
        len(w[k]) == len(ids)
        for w in witnesses
        for k in ("potPubkeys", "runningProducts", "blsSignatures")
    )
    count = len(ids) - 1
    eligible = [
        bool(
            i
            and who.startswith("eth|0x")
            and eth[i]
            and all(w["blsSignatures"][i] for w in witnesses)
        )
        for i, who in enumerate(ids)
    ]
    target.mkdir(parents=True, exist_ok=True)
    windows = []
    for third in range(3):
        lo, hi = 1 + third * count // 3, 1 + (third + 1) * count // 3
        cursor = lo
        for length in (4, 16, 64):
            streak = 0
            for index in range(cursor, hi):
                streak = streak + 1 if eligible[index] else 0
                if streak == length:
                    break
            else:
                continue
            start, stop = index - length + 1, index
            cursor = stop + 1
            wire = bytearray(
                MAGIC + bytes.fromhex(ORIGIN) + struct.pack(">II", start, length)
            )
            for w in witnesses:
                wire.extend(hexbytes(w["runningProducts"][start - 1], 48))
            for i in range(start, stop + 1):
                addr = hexbytes(ids[i][4:], 20)
                assert ids[i] == "eth|0x" + addr.hex()
                wire.extend(addr + hexbytes(eth[i], 65))
                for w in witnesses:
                    for key, size in [
                        ("runningProducts", 48),
                        ("potPubkeys", 96),
                        ("blsSignatures", 48),
                    ]:
                        wire.extend(hexbytes(w[key][i], size))
            name = f"t{third + 1}-n{length}.bin"
            (target / name).write_bytes(wire)
            windows.append(
                dict(
                    file=name,
                    first=start,
                    last=stop,
                    n=length,
                    bytes=len(wire),
                    sha256=hashlib.sha256(wire).hexdigest(),
                )
            )
    manifest = dict(
        source="https://github.com/ethereum/kzg-ceremony",
        archive_sha256=ORIGIN,
        archive_bytes=len(data),
        contributions=count,
        fully_signed=sum(eligible),
        windows=windows,
    )
    (target / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(
        f"Archive validation and projection: {time.perf_counter()-begin:.3f} s; {sum(eligible)}/{count} eligible; {len(windows)} windows"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    project(args.archive, args.target)
