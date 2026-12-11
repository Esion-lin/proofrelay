"""Compute paired deployment metrics, keeping payer accounts as the units of analysis."""
from pathlib import Path
from statistics import median
import argparse
import hashlib
import json
import os
import sys
import time
from benchmark_olas import V, B, STAGES, METHODS, process_group
from olas_records import FIX, load_approved, reconcile, lag, APPROVED_EVENTS, validate_registrations
from olas_public import replay
def stats(values):
    return {"median":median(values),"min":min(values),"max":max(values)}
def with_import(rows):
    return {method:{n:stats([r["fresh_import_ms"]+r["methods"][method][f"{n}_wall_ms"] for r in rows])
                    for n in ("one","two")} for method in METHODS}
def main():
    parser=argparse.ArgumentParser();parser.add_argument("work",type=Path);args=parser.parse_args()
    data=load_approved();groups=reconcile(data)
    obs=[json.loads(p.read_bytes()) for p in sorted(args.work.glob("service-*/observations.json"))]
    assert len(obs)==len(groups) and len({o["payer"] for o in obs})==len(groups)
    regs=validate_registrations(data,json.loads((FIX/"registry-receipts.json").read_bytes()))
    panels=[]; amounts={};raw_native=[]
    for case in obs:
        row={"payer":case["payer"],"service":case["service_id"],"pairs":case["fulfilled_pairs"],"packets":case["packet_events"],
             "blocks":case["sum_delivery_blocks"],"fresh_import_ms":case["import_wall_ms"],"methods":{}}
        for method in METHODS:
            trials=[]
            for t in case["trials"]:
                prep={key:sum(t["preparation"][stage][key] for stage in STAGES[method]) for key in ("ms","cpu_ms")}
                g=t["client_groups"][method]
                trials.append({"prepared_one_ms":g["1"]["ms"],"prepared_two_ms":g["2"]["ms"],
                    "producer_ms":prep["ms"],"one_wall_ms":prep["ms"]+g["1"]["ms"],"two_wall_ms":prep["ms"]+g["2"]["ms"],
                    "one_cpu_ms":prep["cpu_ms"]+g["1"]["cpu_ms"],"two_cpu_ms":prep["cpu_ms"]+g["2"]["cpu_ms"],
                    "bytes_each":t["bytes_per_client"][method]})
            row["methods"][method]={k:median(t[k] for t in trials) for k in trials[0]}
        ledger=[]
        for _ in range(3):
            for n in (1,2):
                clocks,outputs=process_group([[sys.executable,V/"scripts/olas_records.py","--payer",case["payer"]]]*n)
                assert all(x["matched"]==row["pairs"] and x["sum_blocks"]==row["blocks"] for x in outputs)
                ledger.append({"n":n,**clocks})
        ready=[]
        for _ in range(9):
            start=time.perf_counter_ns()
            audit=reconcile(load_approved())[case["payer"]]
            total=sum(map(lag,audit))
            ready.append((time.perf_counter_ns()-start)/1e6)
            assert total==row["blocks"]
        row["ready_ledger_ms"]=median(ready)
        row["ledger_only"]={str(n):median(t["ms"] for t in ledger if t["n"]==n) for n in (1,2)}
        raw_native.append({"service":row["service"],"reads":ledger,"in_process_ms":ready});panels.append(row)
    for method in METHODS:
        amounts[method]={k:stats([r["methods"][method][k] for r in panels]) for k in panels[0]["methods"][method]}
    lags=[lag(p) for pairs in groups.values() for p in pairs]
    output={"sampling":"Exploratory fixed mainnet block window, all on-chain MarketplaceRequest and MarketplaceDelivery events; groups use the actual requester Safe. No filter on elapsed proving, packet count or result.",
        "raw_sources":{"index":data["graph_endpoint"],"node":data["rpc_endpoint"],"first":data["first"],"last":data["last"],"closing_hash":data["last_hash"],
        "approved_evidence_digest":APPROVED_EVENTS,"raw_snapshot_sha256":hashlib.sha256((FIX/"observations.json").read_bytes()).hexdigest()},
        "units":"milliseconds, CPU user+system, bytes per receiver, four Rayon threads; three fresh paired producer trials per payer. n=2 uses two concurrent fresh processes with independently installed receiver files; end-to-end figures sum production stages and actual client group wall. Public transfer time, fetch, setup, and common import excluded.",
        "trust":"Direct delegates source and native; compact replays source and batches originals; aggregate verifies signed derived views and original equations; native endorsement delegates the native equations only. Ledger-only computes count and delay sum from pre-acquired anchored public records; it does not verify the locally issued private-workflow certificates.",
        "absent_public_artifacts":"Olas did not issue ProofRelay signatures or proofs; no inference replayed or independently verified.",
        "verified_registration_receipts":len(regs),"ready_ledger_ms":stats([r["ready_ledger_ms"] for r in panels]),"source_count":sum(map(len,groups.values())),"raw_event_count":len(data["logs"]),"local_packet_count":sum(r["packets"] for r in panels),
        "service_accounts":len(groups),"serving_mechs":len({p["delivery"]["worker"] for pairs in groups.values() for p in pairs}),
        "lag_blocks":{"min":min(lags),"max":max(lags),"total":sum(lags)},
        "aggregation":"median within payer, then median and range across the seven payers; timings are exploratory, not intervals",
        "metrics":amounts,"wall_ms_including_lab_import":with_import(panels),"payers":panels,"raw_ledger_timings":raw_native,
        "checksum_local_binary":hashlib.sha256(B.read_bytes()).hexdigest(),"public_replay":replay(),
        "raw_crypto_timings":obs}
    for k in ("1","2"):output.setdefault("native_ledger_wall_ms",{})[k]=stats([r["ledger_only"][k] for r in panels])
    output["paired_wins_vs_compact"]={m:{k:sum(row["methods"][m][k]<row["methods"]["compact"][k] for row in panels)
        for k in ("prepared_one_ms","one_wall_ms","two_wall_ms","one_cpu_ms","two_cpu_ms","bytes_each")} for m in METHODS if m!="compact"}
    (V/"results/olas-polygon-low-fanout.json").write_text(json.dumps(output,indent=2)+"\n")
    for method,values in amounts.items():print(method,{k:round(v["median"],2) for k,v in values.items()})
    print("ledger",output["native_ledger_wall_ms"],"paired",output["paired_wins_vs_compact"])
if __name__=="__main__":main()
