"""Extract the publicly documented vehicle contribution without filling missing signatures."""

import hashlib
import json
import sys
from pathlib import Path

from project import ORIGIN

raw = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(raw).hexdigest() != ORIGIN:
    raise ValueError("wrong archive")
archive = json.loads(raw)
identity = "eth|0x192ccacdd6da99463e1e8a76223ea07a6cde3479"
index = archive["participantIds"].index(identity)
tracks = []
for transcript in archive["transcripts"]:
    witness = transcript["witness"]
    tracks.append(
        dict(
            old=witness["runningProducts"][index - 1],
            new=witness["runningProducts"][index],
            key=witness["potPubkeys"][index],
            receipt=witness["blsSignatures"][index],
        )
    )
case = dict(
    source="https://blog.ethereum.org/2023/08/02/kzg-special-contributions",
    archive_sha256=ORIGIN,
    index=index,
    identity=identity,
    account=archive["participantEcdsaSignatures"][index],
    tracks=tracks,
)
Path(sys.argv[2]).write_text(json.dumps(case, indent=2) + "\n")
