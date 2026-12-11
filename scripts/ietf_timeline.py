"""Reconstruct the public review docket at revision 09, before either measured ticket."""

import argparse
import hashlib
import json
import re
import urllib.request
import urllib.error
import time
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "evidence/ietf-timeline-v1"
DOC = "draft-ietf-opsawg-rfc5706bis"
API = "https://datatracker.ietf.org/api/v1"
DRAFT = f"https://www.ietf.org/archive/id/{DOC}-09.txt"
EVENTS = f"{API}/doc/docevent/?doc__name={DOC}&limit=1000&format=json"
TICKETS = f"{API}/review/reviewrequest/?doc__name={DOC}&limit=100&format=json"
KINDS = {
    "requested_review",
    "assigned_review_request",
    "closed_review_assignment",
    "closed_review_request",
}
# Two actual last-call requests and one same-document, pre-publication timing control.
CASES = [(25093, "OPSDIR"), (25112, "SECDIR"), (25071, "RTGDIR")]


def stamp(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


def digest(b):
    return hashlib.sha256(b).hexdigest()


def encode(obj):
    return (
        json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    ).encode()


def role(event):
    if "team" in event:
        return event["team"]
    match = re.search(r"\breview by ([A-Z][A-Z0-9]+)\b", event["desc"])
    if not match:
        raise ValueError(f"unrecognized review team for event {event['id']}")
    return match[1]


def archive_tasks(file):
    docket = json.loads(file.read_bytes())
    rows = docket["events"]
    if len({r["id"] for r in rows}) != len(rows) or any(
        r["time"] > docket["publication"]["time"] for r in rows
    ):
        raise ValueError("duplicate or post-cutoff event")
    teams = sorted({role(r) for r in rows})
    return [
        dict(
            role=1 + teams.index(role(r)),
            family="IETF review lifecycle",
            record=r,
            expected=1,
        )
        for r in rows
    ]


def complete(page):
    assert page["meta"]["next"] is None and page["meta"]["total_count"] == len(
        page["objects"]
    )
    return page["objects"]


def build(get):
    all_events = complete(json.loads(get(EVENTS)))
    revisions = sorted(
        (r for r in all_events if r["type"] == "new_revision"), key=lambda r: r["time"]
    )
    [cut] = [r for r in revisions if r["rev"] == "09"]
    events = sorted(
        (r for r in all_events if r["type"] in KINDS and r["time"] <= cut["time"]),
        key=lambda r: (r["time"], r["id"]),
    )
    docket = dict(
        document=DOC,
        publication=cut,
        revision_url=DRAFT,
        revision_sha256=digest(get(DRAFT)),
        event_source=EVENTS,
        event_types=sorted(KINDS),
        events=events,
    )
    requests = {r["id"]: r for r in complete(json.loads(get(TICKETS)))}
    clients = []
    for ident, team in CASES:
        req = requests[ident]
        at_request = max(
            (r for r in revisions if r["time"] <= req["time"]), key=lambda r: r["time"]
        )
        [event] = [
            r
            for r in all_events
            if r["type"] == "requested_review"
            and r["time"] == req["time"]
            and r["by"] == req["requested_by"]
            and role(r) == team
        ]
        link = f"{API}/review/reviewassignment/?review_request={ident}&format=json"
        [a] = [
            r
            for r in complete(json.loads(get(link)))
            if r["completed_on"] and r["reviewed_rev"] == "09"
        ]
        assert req["doc"] == cut["doc"] and a["review_request"] == req["resource_uri"]
        assert a["completed_on"] >= a["assigned_on"] >= req["time"]
        clients.append(
            dict(
                ticket=ident,
                team=team,
                request=req,
                request_event=event,
                active_revision=at_request,
                assignment={
                    k: a[k]
                    for k in (
                        "id",
                        "resource_uri",
                        "review",
                        "assigned_on",
                        "completed_on",
                        "reviewed_rev",
                        "result",
                    )
                },
                seconds_from_publication=int(
                    (stamp(req["time"]) - stamp(cut["time"])).total_seconds()
                ),
            )
        )
    assert (
        clients[0]["request"]["requested_by"] != clients[1]["request"]["requested_by"]
    )
    assert [q["active_revision"]["rev"] for q in clients] == ["09", "09", "08"]
    return docket, clients


def fetch(url):
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as res:
                return res.read()
        except (urllib.error.URLError, TimeoutError) as err:
            if (
                isinstance(err, urllib.error.HTTPError)
                and err.code < 500
                and err.code != 429
            ):
                raise
            if attempt == 2:
                raise
            time.sleep(attempt + 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-online", action="store_true")
    args = parser.parse_args()
    tasks = archive_tasks(FIX / "archive.json")
    if args.check_online:
        for name, obj in zip(("archive.json", "requests.json"), build(fetch)):
            if json.loads((FIX / name).read_bytes()) != obj:
                raise ValueError(f"upstream snapshot differs: {name}")
    print(len(tasks), "records;", len({t["role"] for t in tasks}), "teams")
