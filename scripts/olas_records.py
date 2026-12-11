"""Offline audit of a fixed Polygon marketplace event window; fetch uses read-only APIs."""
import argparse
import hashlib
import json
import time
import subprocess
from pathlib import Path

V=Path(__file__).resolve().parents[1]
FIX=V/"fixtures/olas-polygon-v1"
GRAPH="https://subgraph.autonolas.tech/subgraphs/name/marketplace-polygon-v6_1_0"
RPC="https://polygon.drpc.org"
MARKET="0x343f2b005cf6d70ba610cd9f1f1927049414b582"
REQUEST="0xb1ea35a385d4517ac7b3fb0eac4f62db4f0c5b4cf8b7aef789bbd1db097edb25"
DELIVERY="0x894bb814a80f77e14febccf552394d95b38cc21a6dda1b0cf26434433fdf3e4c"
FIRST,LAST=96_960_000,96_999_999
def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":")).encode()
def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()
def ledger_projection(data):
    """Stable commitment across refetches from a later index head."""
    return {"chain_id":data["chain_id"],"market":data["market"],"first":data["first"],
            "last":data["last"],"last_hash":data["last_hash"],
            "logs":sorted(data["logs"],key=index_key),
            "registrations":{k:sorted(v,key=lambda r:r["transactionHash"]) for k,v in data["registrations"].items()}}
def load_approved():
    data=json.loads((FIX/"observations.json").read_bytes())
    if digest(ledger_projection(data))!=APPROVED_EVENTS:
        raise ValueError("snapshot differs from the installed public evidence")
    return data
def lag(pair):
    return index_key(pair["delivery"]["log"])[0]-index_key(pair["request"]["log"])[0]
APPROVED_EVENTS="ef85956769efb750990d13075fc434c5cf54081543490e860f5e0da3a10cf51b"

def post(url,obj):
    for i in range(3):
        try:
            reply=subprocess.run(["curl","--location","--silent","--show-error","--fail-with-body","--max-time","35",
                "-H","Content-Type: application/json","--data-binary","@-",url],
                input=canonical(obj),capture_output=True)
            if reply.returncode:
                raise OSError(f"{url}: {reply.stderr.decode()[:150]} {reply.stdout.decode()[:170]}")
            data=json.loads(reply.stdout)
            if "errors" in data or "error" in data: raise ValueError(data.get("errors",data.get("error")))
            return data
        except (OSError,ValueError):
            if i==2:raise
            time.sleep(i+1)
def validate_registrations(data,receipts):
    by_tx={r["transactionHash"].lower():r for r in receipts}
    verified=[]
    for kind,rows in data["registrations"].items():
        for row in rows:
            r=by_tx[row["transactionHash"].lower()]
            if int(r["status"],16)!=1 or int(r["blockNumber"],16)!=int(row["blockNumber"]) or int(row["blockNumber"])>=FIRST:
                raise ValueError("unsuccessful or late registration")
            if kind=="payers":
                emitter="0xe3607b00e75f6405248323a9417ff6b39b244b50"
                fields=["0x2d53f895cd5faf3cddba94a25c2ced2105885b5b37450ff430ffa3cbdf332c74",
                        "0x"+int(row["serviceId"]).to_bytes(32,"big").hex(),"0x"+row["multisig"][2:].rjust(64,"0")]
            elif kind=="workers":
                emitter=MARKET
                fields=["0x46e1ca45c09520471c43e2e88eca33bb51803011cfd456933629dcc645ecacd6",
                        "0x"+row["mech"][2:].rjust(64,"0"),"0x"+int(row["serviceId"]).to_bytes(32,"big").hex()]
            else:raise ValueError("unknown service type")
            matches=[l for l in r["logs"] if l["address"].lower()==emitter and l["topics"][:3]==fields and
                       l["transactionHash"]==r["transactionHash"] and l["blockHash"]==r["blockHash"] and not l.get("removed",False)]
            if len(matches)!=1:raise ValueError("registration receipt did not bind service and address")
            verified.append({k:r[k] for k in ("transactionHash","status","blockNumber","blockHash")}|{"logs":matches})
    return verified
def store_registrations(data,receipts):
    verified=validate_registrations(data,receipts)
    (FIX/"registry-receipts.json").write_bytes(canonical(verified)+b"\n")
def rpc(method,params):
    return post(RPC,{"jsonrpc":"2.0","id":1,"method":method,"params":params})["result"]
def graph(query):
    return post(GRAPH,{"query":query})["data"]
def fetch():
    if (FIX/"observations.json").exists():raise FileExistsError("snapshot already exists")
    snapshot=graph("{_meta{block{number hash}}}")["_meta"]["block"]
    assert snapshot["number"]>=LAST
    where="first:1000,orderBy:id,where:{blockNumber_gte:%d,blockNumber_lte:%d}"%(FIRST,LAST)
    events=graph("{q:marketplaceRequests("+where+"){id requester priorityMech requestIds numRequests blockNumber transactionHash} d:marketplaceDeliveries("+where+"){id deliveryMech requestIds deliveredRequests blockNumber transactionHash}}")
    if max(map(len,events.values()))>=1000:raise ValueError("paginate this window before use")
    addrs=sorted({x["requester"].lower() for x in events["q"]})
    mechs=sorted({x["deliveryMech"].lower() for x in events["d"]})
    registrations=graph("{payers:createMultisigWithAgents_collection(first:1000,where:{multisig_in:%s,blockNumber_lte:%d}){serviceId multisig blockNumber transactionHash} workers:createMeches(first:1000,where:{mech_in:%s,blockNumber_lte:%d}){mech serviceId transactionHash blockNumber}}"%(json.dumps(addrs),FIRST-1,json.dumps(mechs),FIRST-1))
    FIX.mkdir(parents=True,exist_ok=True)
    (FIX/"indexed.json").write_bytes(canonical({"snapshot":snapshot,"events":events,"registrations":registrations})+b"\n")
    header=rpc("eth_getBlockByNumber",[hex(LAST),False])
    assert int(header["number"],16)==LAST
    logs=[]
    # The public provider allows 100 blocks per filter. Ten bounded reads share a transport.
    for base in range(FIRST,LAST+1,1000):
        batch=[{"jsonrpc":"2.0","id":start,"method":"eth_getLogs","params":[{"address":MARKET,
            "fromBlock":hex(start),"toBlock":hex(min(start+99,LAST)),"topics":[[REQUEST,DELIVERY]]}]}
            for start in range(base,min(base+999,LAST)+1,100)]
        answers=post(RPC,batch)
        if not isinstance(answers,list) or {a["id"] for a in answers}!={a["id"] for a in batch}:
            raise ValueError(f"RPC batch not complete: {str(answers)[:220]}")
        for answer in answers:
            if "error" in answer:raise ValueError(answer["error"])
            logs.extend(answer["result"])
        print("scanned through",min(base+999,LAST),"logs",len(logs),flush=True)
        time.sleep(.65)
    if rpc("eth_getBlockByNumber",[hex(LAST),False])["hash"]!=header["hash"]: raise ValueError("head changed")
    data={"chain_id":137,"market":MARKET,"first":FIRST,"last":LAST,"last_hash":header["hash"],"index_head_at_fetch":snapshot,
          "last_timestamp":int(header["timestamp"],16),"graph_endpoint":GRAPH,"rpc_endpoint":RPC,
          "subgraph":events,"registrations":registrations,"logs":logs}
    counts=reconcile(data)
    FIX.mkdir(parents=True,exist_ok=True);(FIX/"observations.json").write_bytes(canonical(data)+b"\n")
    hashes=[r["transactionHash"] for kind in ("payers","workers") for r in registrations[kind]]
    replies=post(RPC,[{"id":i,"jsonrpc":"2.0","method":"eth_getTransactionReceipt","params":[h]} for i,h in enumerate(hashes)])
    store_registrations(data,[r["result"] for r in replies])
    print("saved",len(logs),"logs,",sum(map(len,counts.values())),"matched pairs")
def index_key(event):
    return (int(event["blockNumber"],16),int(event["transactionIndex"],16),int(event["logIndex"],16))
def fields(log):
    raw=bytes.fromhex(log["data"][2:]);topics=log["topics"]
    def word(offset):
        if offset%32 or offset+32>len(raw):raise ValueError("ABI word outside event")
        return raw[offset:offset+32]
    def uint(offset):return int.from_bytes(word(offset),"big")
    def array(head):
        start=uint(head);length=uint(start)
        if length>len(raw)//32:raise ValueError("ABI count")
        return [word(start+32*(i+1)) for i in range(length)]
    def address(w):
        if w[:12]!=bytes(12):raise ValueError("address padding")
        return "0x"+w[12:].hex()
    assert log["address"].lower()==MARKET and not log.get("removed",False)
    role=address(bytes.fromhex(topics[1][2:]))
    if topics[0]==REQUEST:
        assert len(topics)==3
        ids=array(32);count=uint(0);base=uint(64);assert uint(base)==len(ids)==count
        result=[]
        for i,rid in enumerate(ids):
            off=base+32+uint(base+32*(i+1));length=uint(off)
            if length==0 or off+32+length>len(raw):raise ValueError("request payload")
            result.append(("0x"+rid.hex(),address(bytes.fromhex(topics[2][2:])),role,True))
        return result
    assert topics[0]==DELIVERY and len(topics)==2
    payers,ids,ok=array(0),array(64),array(96)
    assert len(ids)==len(payers)==len(ok)==uint(32)
    assert all(int.from_bytes(v,"big") in (0,1) for v in ok)
    return [("0x"+r.hex(),address(a),role,bool(int.from_bytes(v,"big"))) for r,a,v in zip(ids,payers,ok)]
def reconcile(data):
    if (data["chain_id"],data["market"],data["first"],data["last"])!=(137,MARKET,FIRST,LAST):raise ValueError("window")
    by_topic={REQUEST:{},DELIVERY:{}}
    for topic,k in ((REQUEST,"q"),(DELIVERY,"d")):
        for row in data["subgraph"][k]:
            # Graph Node Bytes.concatI32(event.logIndex) uses little-endian log index.
            tx=row["transactionHash"].lower(); key=(tx,int.from_bytes(bytes.fromhex(row["id"][len(tx):]),"little"))
            if not row["id"].startswith(tx) or key in by_topic[topic]:raise ValueError("index collision")
            by_topic[topic][key]=row
    requested={};delivered={}; seen=set(); used_positions=set()
    for log in sorted(data["logs"],key=index_key):
        height,_,index=index_key(log);topic=log["topics"][0];tx=log["transactionHash"].lower()
        if not FIRST<=height<=LAST or (height,index) in used_positions:raise ValueError("repeated or out-of-window log")
        used_positions.add((height,index));idx=by_topic[topic][tx,index];seen.add((topic,tx,index))
        normalized=fields(log)
        if height!=int(idx["blockNumber"]) or [x[0] for x in normalized]!=idx["requestIds"]:raise ValueError("RPC/index disagreement")
        for item,(rid,payer,mech,ok) in enumerate(normalized):
            if topic==REQUEST:
                if payer!=idx["requester"] or mech!=idx["priorityMech"] or rid in requested:raise ValueError("request identity")
                requested[rid]=dict(payer=payer,priority=mech,log=log,item=item)
            else:
                if mech!=idx["deliveryMech"] or ok!=idx["deliveredRequests"][item]:raise ValueError("delivery fields")
                if ok:
                    if rid in delivered:raise ValueError("duplicate successful delivery")
                    delivered[rid]=dict(payer=payer,worker=mech,log=log,item=item)
    if len(seen)!=sum(map(len,by_topic.values())):raise ValueError("incomplete index/RPC agreement")
    groups={}
    for rid,q in requested.items():
        d=delivered.get(rid)
        if not d:raise ValueError("window has an unsettled request; define a pending case")
        if q["payer"]!=d["payer"] or index_key(q["log"])>=index_key(d["log"]):raise ValueError("mismatched payer or chronology")
        groups.setdefault(q["payer"],[]).append(dict(request_id=rid,request=q,delivery=d))
    return groups
if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--fetch",action="store_true");parser.add_argument("--payer");parser.add_argument("--snapshot-dir",type=Path,default=FIX);args=parser.parse_args()
    FIX=args.snapshot_dir
    if args.fetch:fetch()
    else:
        data=load_approved();groups=reconcile(data)
        if args.payer:
            pairs=groups[args.payer]
            print(json.dumps({"payer":args.payer,"matched":len(pairs),"sum_blocks":sum(map(lag,pairs))}))
        else: print(json.dumps({payer:len(pairs) for payer,pairs in groups.items()},indent=2))
