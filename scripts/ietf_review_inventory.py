"""Recover the eleven completed early reviews explicitly listed in the dated shepherd report."""

import argparse
import json
import re
from html.parser import HTMLParser
from pathlib import Path

import ietf_timeline as t


class ReviewText(HTMLParser):
    def __init__(self, title):
        super().__init__()
        self.title = title
        self.header = self.armed = self.inside = False
        self.parts = []
        self.matches = 0

    def handle_starttag(self, tag, attrs):
        classes = dict(attrs).get("class", "").split()
        if tag == "div" and "card-header" in classes:
            self.header = True
        if self.armed and tag == "pre" and "pasted" in classes:
            self.armed = False
            self.inside = True
            self.matches += 1

    def handle_endtag(self, tag):
        if tag == "div":
            self.header = False
        if tag == "pre":
            self.inside = False

    def handle_data(self, data):
        if self.header and data.strip() == self.title:
            self.armed = True
        if self.inside:
            self.parts.append(data)


def build(get):
    events = t.complete(json.loads(get(t.EVENTS)))
    [cut] = [r for r in events if r["type"] == "new_revision" and r["rev"] == "09"]
    [shepherd] = [r for r in events if r["id"] == 1221301]
    scope = re.search(
        r"and received: (.*?)\.\s+The authors addressed", shepherd["desc"], re.S
    )
    teams = re.findall(r"\b[A-Z]{3,}\b", scope[1])
    if len(set(teams)) != 11:
        raise ValueError("unexpected shepherd roster")
    tickets = t.complete(json.loads(get(t.TICKETS)))
    records = []
    for req in tickets:
        if not req["type"].endswith("early/"):
            continue
        u = f'{t.API}/review/reviewassignment/?review_request={req["id"]}&format=json'
        for a in t.complete(json.loads(get(u))):
            if (
                not a["completed_on"]
                or a["completed_on"] > shepherd["time"]
                or not a["review"]
            ):
                continue
            name = a["review"].split("/")[-2]
            team = name.split("-early-")[0].split("-")[-1].upper()
            if team not in teams:
                raise ValueError("completed review omitted from roster")
            url = f"{t.API}/doc/docevent/?doc__name={name}&type=new_revision&limit=100&format=json"
            versions = t.complete(json.loads(get(url)))
            pub = max(
                (r for r in versions if r["time"] <= shepherd["time"]),
                key=lambda r: r["rev"],
            )
            title = f'{name}-{pub["rev"]}'
            link = f'https://datatracker.ietf.org/doc/{name}/{pub["rev"]}/'
            html = get(link)
            parsed = ReviewText(title)
            parsed.feed(html.decode())
            body = "".join(parsed.parts).replace("\r\n", "\n").encode()
            if parsed.matches != 1 or not body.strip():
                raise ValueError(f"review body missing {title}")
            records.append(
                dict(
                    id=pub["id"],
                    time=pub["time"],
                    team=team,
                    assignment=a["id"],
                    ticket=req["id"],
                    reviewed_revision=a["reviewed_rev"],
                    body_url=link,
                    body_sha256=t.digest(body),
                    body_bytes=len(body),
                    result=a["result"],
                )
            )
    if sorted(r["team"] for r in records) != sorted(teams):
        raise ValueError("roster differs from actual reports")
    return dict(
        document=t.DOC,
        publication=cut,
        inventory_event={k: v for k, v in shepherd.items() if k != "desc"},
        inventory_text_sha256=t.digest(shepherd["desc"].encode()),
        listed_teams=teams,
        revision_url=t.DRAFT,
        revision_sha256=t.digest(get(t.DRAFT)),
        events=sorted(records, key=lambda r: (r["time"], r["id"])),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--check-online", action="store_true", required=True)
    p.parse_args()
    assert build(t.fetch) == json.loads((t.FIX / "inventory.json").read_bytes())
