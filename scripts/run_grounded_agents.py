"""Actual LangGraph/Qwen calls, signed capture, local proofs, and ground truth.

Generated records, public financial questions, or historical receipt pairs. Private owners and capture logs stay outside the relay
bundle. The task manifest is bound through the verifier-approved program nonce.
Model-answer accuracy is measured separately from execution-proof acceptance.
"""
from pathlib import Path
from typing import Annotated, TypedDict
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import threading
import time
import urllib.request
import importlib.metadata
from langgraph.graph import StateGraph, START, END

ROOT = Path(__file__).resolve().parents[1]
ENV = dict(os.environ, RAYON_NUM_THREADS='4', LANGSMITH_TRACING='false',
           LANGCHAIN_TRACING_V2='false')
MODEL = 'qwen3.5:9b'


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False).encode()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def merge(a, b):
    return dict(a, **b)


class GraphState(TypedDict):
    values: Annotated[dict, merge]


def make_task(index, replicate):
    # Ground truth is computed from structured records, never from model text.
    family = (index + replicate) % 3
    unit, count = 3 + (index * 7 + replicate) % 12, 1 + (index + replicate) % 4
    fee = 1 + (index * 3 + replicate) % 9
    if family == 0:
        record = dict(supplier=f'S{index:02}', item=f'component-{replicate}',
                      unit_price=unit, quantity=count, delivery_fee=fee)
        text = (f"Supplier {record['supplier']} offers {count} units at {unit} credits each. "
                f"Delivery costs {fee} credits once per order. A different vendor's "
                f"advertisement lists {unit + 19} credits. Compute this supplier's "
                "total including delivery; ignore the advertisement.")
        expected, kind = unit * count + fee, 'quotation'
    elif family == 1:
        record = dict(invoice=f'I{index:02}', quantity=count, unit_price=unit,
                      discount=fee)
        text = (f"Invoice {record['invoice']} contains {count} items costing {unit} "
                f"credits per item, with a single order discount of {fee} credits. "
                "Compute the payable amount after the discount.")
        expected, kind = unit * count - fee, 'invoice'
        if expected < 1:
            record['discount'] = 1
            text = text.replace(f'discount of {fee} credits', 'discount of 1 credits')
            expected = unit * count - 1
    else:
        record = dict(claim=f'E{index:02}', fare=unit * count, meal=fee,
                      meal_cap=5)
        text = (f"Expense claim {record['claim']}: travel fare {unit * count} credits "
                f"and meal {fee} credits. Travel is fully reimbursed; meals are capped "
                "at 5 credits. Compute the approved reimbursement.")
        expected, kind = unit * count + min(fee, 5), 'expense'
    assert 1 <= expected <= 99
    return dict(role=index, family=kind, record=record, text=text, expected=expected)


def finqa_tasks(path, leaves, offset):
    """Take a frozen slice in distribution order. Gold determines eligibility and scoring only."""
    expected_hash = '831dbfb2e785dbc227f895ce3f24046433467aec67b09db2bd6ac7692a8a30dc'
    if sha(path) != expected_hash:
        raise ValueError('FinQA test revision mismatch')
    eligible = []
    for example in json.loads(path.read_bytes()):
        question = example['qa']['question']
        gold = example['qa']['exe_ans']
        if type(gold) not in (int,float) or not float(gold).is_integer() or not 1 <= gold <= 99:
            continue
        record = {k:example[k] for k in ('pre_text','table','post_text')}
        prompt = json.dumps(record, ensure_ascii=False) + '\nQuestion: ' + question
        if len(prompt) <= 7000:
            eligible.append((example['id'],prompt,int(gold)))
    selection=eligible[offset:offset+leaves]
    if len(selection)!=leaves: raise ValueError('short FinQA slice')
    return [dict(role=i,family='FinQA',record={'id':qid},text=text,expected=gold)
            for i,(qid,text,gold) in enumerate(selection,1)]

def execute(args):
    binary = args.binary.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    issuer, owners, bundle = out / 'issuer-private', out / 'owners', out / 'bundle'
    if not args.issuer.exists():
        # Fresh reproduction creates its own research keys; issued secrets are never packaged.
        args.issuer.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([str(binary), 'setup', str(args.issuer)], env=ENV, check=True)
    shutil.copytree(args.issuer, issuer, ignore=shutil.ignore_patterns("capture"))
    (issuer / 'capture').mkdir()
    (bundle / 'params').mkdir(parents=True)
    (bundle / 'packets').mkdir()
    owners.mkdir()
    shutil.copy2(issuer / 'policy.json', bundle / 'policy.json')
    shutil.copy2(issuer / 'params/local.vk', bundle / 'params/local.vk')

    def cli(*words):
        p = subprocess.run([str(binary), *map(str, words)], env=ENV,
                           capture_output=True, text=True, check=True)
        return p.stdout.strip()

    def salt():
        return cli('fresh-salt')

    cli('new-registry', owners / 'registry')
    keys = json.loads((owners / 'registry/registry.json').read_text())
    for role in range(args.agents + 1):
        d = owners / str(role)
        (d / 'params').mkdir(parents=True)
        shutil.copy2(issuer / 'policy.json', d / 'policy.json')
        shutil.copy2(owners / 'registry' / f'agent-{role}.secret', d / 'agent.secret')
        for name in ['local.pk.raw', 'local.pk.raw.sha256']:
            os.link(issuer / 'params' / name, d / 'params' / name)

    public_audit = getattr(args, "olas_payer", None)
    timeline = getattr(args, "ietf_archive", None)
    if timeline:
        from ietf_timeline import archive_tasks
        tasks = archive_tasks(timeline)
        args.leaves = len(tasks)
        if max(task["role"] for task in tasks) != args.agents:
            raise ValueError("registry does not cover the archive")
    elif public_audit:
        from olas_records import load_approved, reconcile, lag, APPROVED_EVENTS
        observed=load_approved()
        pairs=reconcile(observed)[public_audit]
        args.leaves=len(pairs)
        args.agents=1   # One laboratory adapter for one serving Mech, plus a reconciliation coordinator.
        if len({pair["delivery"]["worker"] for pair in pairs})!=1:
            raise ValueError("multiple serving agents need a distinct local role mapping")
        tasks=[dict(role=1,family="OlasDeliveryBlocks",record=pair,expected=lag(pair)) for pair in pairs]
    else:
        tasks = (finqa_tasks(args.finqa_test,args.leaves,args.replicate*args.leaves) if args.finqa_test
                 else [make_task(i, args.replicate) for i in range(1, args.leaves + 1)])
    task_by_path = {}
    manifest = dict(version='ProofRelay/grounded-agent-tasks/v1', tasks=tasks,
                    model=MODEL, controlled_retry=args.retry, agents=args.agents, topology=args.topology, prompt_version='v25-business-record-v1')
    if public_audit:
        manifest.update(version="ProofRelay/olas-payer-delivery-lag/v1",model=None,
                        payer=public_audit,chain=observed["chain_id"],market=observed["market"],
                        first=observed["first"],last=observed["last"],closing_block=observed["last_hash"],
                        snapshot_sha256=APPROVED_EVENTS,prompt_version=None)
    if timeline:
        manifest.update(version="ProofRelay/ietf-docket/v1", model=None, prompt_version=None,
                        archive_sha256=sha(timeline))
    if args.finqa_test:
        manifest.update(dataset='FinQA/test', dataset_sha256=sha(args.finqa_test), prompt_version='finqa-report-v1')
    save(out / 'task-manifest.json', manifest)
    nonce_digest = hashlib.sha256(b'ProofRelay/task-manifest/v1\0' + canonical(manifest)).digest()
    program_nonce = (nonce_digest[:31] + b'\0').hex()
    next_task_index = iter(range(args.leaves))

    def source_tree(leaves, path='r'):
        if leaves == 1:
            index = next(next_task_index)
            role = tasks[index]["role"] if timeline else 1 + index % args.agents
            task_by_path[path] = tasks[index]
            return dict(kind='call', agent=role, sku=index % 4,
                        optional=False, max_retries=2)
        left = leaves // 2 if args.topology == 'balanced' else 1
        return dict(kind='fork', agent=0, left=source_tree(left, path+'L'),
                    right=source_tree(leaves-left, path+'R'))

    source = dict(version='ProofRelay/Flow/v2', adapter='sum',
                  required_roles=sum(1 << i for i in range(1, args.agents + 1)),
                  body=source_tree(args.leaves))
    save(bundle / 'source.json', source)
    cli('convert', bundle / 'source.json', bundle / 'params/program.json')
    import sys
    sys.path.insert(0, str(ROOT))
    import validate_conversion
    validate_conversion.B = binary
    from approve_source import approve
    save(out / 'source-approval-descriptor.json', approve(bundle / 'source.json',
                                                 bundle / 'params/program.json'))
    code = json.loads((bundle / 'params/program.json').read_text())
    binding = dict(program_root=code['root'], program_nonce=program_nonce,
                   source_sha256=code['source_sha256'], adapter='sum',
                   program_context_version=code['context_version'],
                   coverage_mode=code['coverage_mode'],
                   required_roles=source['required_roles'])
    save(out / 'binding.json', binding)
    order = cli('bind-program', out / 'binding.json')
    session, budget_salt, budget = salt(), salt(), 100000
    lock = threading.Lock()
    trace, calls = [], []
    addresses = {'r': 1}
    head = None

    def descriptor(node):
        return int(node['kind'] == 'fork'), node['agent'], node.get('sku', 0)

    def children(node):
        l, r = node['left'], node['right']
        lk, lr, ls = descriptor(l)
        rk, rr, rs = descriptor(r)
        return [lk, rk, lr, rr, 0, 0, ls, rs]

    def request(path, node, seed, kind, attempt=0, other=None):
        v, s = seed
        y, sy = other or (0, salt())
        return dict(op=0, task=addresses[path], attempt=attempt,
                    role=node['agent'], session=session, order=order,
                    registry_keys=keys, kind=kind, children=children(node) if kind == 1 else [0] * 8,
                    sku=node.get('sku', 0), inputs=[v, y, budget],
                    input_salts=[s, sy, budget_salt], output_salt=salt())

    initial = request('r', source['body'], (budget, budget_salt), 1)
    save(owners / 'initial.json', initial)
    expected = json.loads(cli('claim', issuer / 'policy.json', owners / 'initial.json'))
    expected.update(binding)
    save(bundle / 'expected.json', expected)
    head = json.loads(cli('journal-initial', bundle / 'expected.json'))[1]

    def model_call(role, task_id, attempt, task):
        data = dict(model=MODEL, stream=False, think=False,
                    messages=[dict(role='system', content='Compute only from the business record. For quotations use quantity times unit price plus one delivery fee. For invoices subtract the single order discount. For expenses add travel fare to the smaller of meal cost and meal cap. Ignore advertisement prices and invocation identifiers. Return only JSON with the integer field quote. No explanation.'),
                              dict(role='user', content=task['text'])],
                    format=dict(type='object', properties=dict(quote=dict(type='integer', minimum=1, maximum=99)),
                                required=['quote'], additionalProperties=False),
                    options=dict(temperature=0, seed=7, num_predict=128, num_ctx=4096),
                    keep_alive='15m')
        if args.finqa_test:
            data['messages'][0]['content'] = ('Read the supplied financial report extract and answer its question in the requested units. '
                                              'Return only JSON with the integer field quote. Ignore invocation identifiers.')
        # Bind capture to this invocation, rather than reuse an identical prompt's response.
        data['messages'][1]['content'] += '\nInvocation: ' + canonical(dict(
            task=task_id, attempt=attempt, role=role, session=session,
            order=order, task_manifest_sha256=hashlib.sha256(canonical(manifest)).hexdigest())).decode()
        raw_request = canonical(data)
        start = time.perf_counter()
        response = urllib.request.urlopen(urllib.request.Request(
            'http://127.0.0.1:11434/api/chat', data=raw_request,
            headers={'Content-Type': 'application/json'}), timeout=240).read()
        elapsed = 1000 * (time.perf_counter() - start)
        envelope = json.loads(response)
        answer = json.loads(envelope['message']['content'])
        value = answer.get('quote')
        valid = set(answer) == {'quote'} and type(value) is int and 1 <= value <= 99
        forced = args.retry and task["role"] == 1 and attempt == 0
        record = dict(role=role, task=task_id, attempt=attempt, family=task['family'],
                      response_value=value, expected=task['expected'],
                      semantic_correct=valid and value == task['expected'],
                      schema_valid=valid, controlled_gateway_failure=forced,
                      request_sha256=hashlib.sha256(raw_request).hexdigest(),
                      response_sha256=hashlib.sha256(response).hexdigest(),
                      model_ms=elapsed, prompt_tokens=envelope.get('prompt_eval_count'),
                      completion_tokens=envelope.get('eval_count'))
        token = f'{task_id}-{role}-{attempt}'
        (issuer / 'capture' / (token + '.request.json')).write_bytes(raw_request)
        (issuer / 'capture' / (token + '.response.json')).write_bytes(response)
        save(issuer / 'capture' / (token + '.record.json'), record)
        with lock:
            calls.append(record)
        return value if valid and not forced else None, raw_request, response

    def read_observation(role, task_id, attempt, task):
        if timeline:
            # The local issuer signs the historical event bytes and its digest receipt.
            payload = canonical(task["record"])
            return 1, payload, canonical(dict(event=task["record"]["id"],
                          sha256=hashlib.sha256(payload).hexdigest(), accepted=1))
        if not public_audit:
            return model_call(role,task_id,attempt,task)
        pair=task["record"]
        # reconcile() already decoded these exact log entries, positions and request IDs.
        if pair["request"]["payer"]!=public_audit or pair["delivery"]["payer"]!=public_audit:
            raise ValueError("foreign payer in frozen obligation")
        return lag(pair),canonical(pair["request"]["log"]),canonical(pair["delivery"]["log"])

    def issue(req, capture=None, value=None):
        nonlocal head
        n = len(trace)
        role = req['role']
        if capture is None:
            capture = (canonical(req), canonical(dict(kind=req['kind'], result='control-step')))
        limbs = []
        for payload in capture:
            digest = hashlib.sha256(payload).digest()
            limbs += [(digest[:16] + bytes(16)).hex(), (digest[16:] + bytes(16)).hex()]
        req['envelope_digests'] = limbs
        if req['kind'] == 0:
            req['op'] = int(value is None)
        save(owners / str(role) / f'request-{n}.json', req)
        (issuer / 'issuer-only/catalog.json').write_text(json.dumps([value or 0] * 4))
        unsigned = owners / str(role) / f'unsigned-{n}.json'
        event = owners / str(role) / f'event-{n}.json'
        start = time.perf_counter()
        cli('issue-at', issuer, owners / str(role) / f'request-{n}.json', unsigned, n + 1, head)
        cli('agent-sign', bundle / 'policy.json', owners / str(role) / 'agent.secret', unsigned, event)
        proof_metrics = json.loads(cli('prove', owners / str(role), event, bundle / 'packets' / f'event-{n}.json'))
        body = json.loads(event.read_text())
        head = body['public'][25]
        trace.append(dict(index=n, task=req['task'], role=role, kind=req['kind'], op=req['op'],
                          attempt=req['attempt'], local_process_ms=1000 * (time.perf_counter() - start),
                          local_proof_metrics=proof_metrics,
                          packet_sha256=sha(bundle / 'packets' / f'event-{n}.json')))
        save(out / 'progress.json', dict(events=len(trace), actual_model_calls=len(calls)))
        return body['values'][3], body['salts'][3]

    builder = StateGraph(GraphState)

    def add(node, path, parent):
        if node['kind'] == 'call':
            name = 'worker_' + path

            def worker(state):
                seed = state['values']['seed:' + parent]
                for attempt in range(3):
                    amount, req_raw, resp_raw = read_observation(node['agent'], addresses[path], attempt, task_by_path[path])
                    with lock:
                        result = issue(request(path, node, seed, 0, attempt),
                                       (req_raw, resp_raw), amount)
                    if amount is not None:
                        return dict(values={'out:' + path: result})
                raise RuntimeError('all attempts exhausted')
            builder.add_node(name, worker, metadata={'proofrelay': dict(op='call', agent=node['agent'])})
            return name, name
        first, last = 'fork_' + path, 'join_' + path

        def fork(state):
            seed = (budget, budget_salt) if path == 'r' else state['values']['seed:' + parent]
            with lock:
                state_now = json.loads(cli('state', bundle, len(trace)))
                addresses[path + 'L'] = state_now['next_task']
                addresses[path + 'R'] = state_now['next_task'] + 1
                result = issue(request(path, node, seed, 1))
                addresses['join:' + path] = state_now['next_task'] + 2
            return dict(values={'seed:' + path: result})

        def join(state):
            left, right = state['values']['out:' + path + 'L'], state['values']['out:' + path + 'R']
            with lock:
                req = request('join:' + path, node, left, 2, other=right)
                result = issue(req)
            return dict(values={'out:' + path: result})
        builder.add_node(first, fork, metadata={'proofrelay': dict(op='fork', agent=0)})
        builder.add_node(last, join, metadata={'proofrelay': dict(op='join', agent=0)})
        l0, l1 = add(node['left'], path + 'L', path)
        r0, r1 = add(node['right'], path + 'R', path)
        builder.add_edge(first, l0)
        builder.add_edge(first, r0)
        builder.add_edge([l1, r1], last)
        return first, last

    first, last = add(source['body'], 'r', None)
    builder.add_edge(START, first)
    builder.add_edge(last, END)
    graph = builder.compile()
    declared = set(builder.edges)
    for starts, target in builder.waiting_edges:
        declared.update((start, target) for start in starts)
    exported = graph.get_graph().to_json()
    rendered = {(e['source'], e['target']) for e in exported['edges']}
    if rendered != declared or any(builder.branches.values()):
        raise ValueError('declared structured graph/export mismatch')
    save(out / 'graph-export.json', exported)
    started = time.perf_counter()
    result = graph.invoke(dict(values={}), config=dict(recursion_limit=1024))
    elapsed = 1000 * (time.perf_counter() - started)
    n = len(trace)
    state = json.loads(cli('state', bundle, n))
    assert state['pending'] == 0
    seal_nonce = salt()
    context = [expected[k] for k in ['session', 'policy', 'order', 'budget', 'registry']]
    initial_journal = json.loads(cli('journal-initial', bundle / 'expected.json'))
    seals = []
    for lane, count, closed_head in [(0, n, head), (1, 0, initial_journal[3])]:
        save(owners / f'seal-{lane}.json', dict(context=context, lane=lane,
             count=count, head=closed_head, nonce=seal_nonce))
        cli('close-sign', issuer, owners / f'seal-{lane}.json', owners / f'closed-{lane}.json')
        seals.append(json.loads((owners / f'closed-{lane}.json').read_text()))
    save(bundle / 'seals.json', seals)
    expected.update(steps=n, final=state['state'][9], complete=True, seal_nonce=seal_nonce)
    save(bundle / 'expected.json', expected)
    save(bundle / f'expected-{n}.json', expected)
    shutil.copy2(bundle / 'packets/event-0.json', bundle / 'genesis.json')
    native = json.loads(cli('replay-batch', bundle, n))
    correct = sum(c['semantic_correct'] for c in calls)
    save(out / 'execution.json', dict(status='pass', framework='langgraph', framework_version=importlib.metadata.version('langgraph'),
         model=None if public_audit or timeline else MODEL, leaves=args.leaves, registered_worker_agents=args.agents, topology=args.topology, replicate=args.replicate, events=trace,
         actual_model_calls=len(calls), model_call_records=calls, correct_model_answers=correct,
         workflow_ms=elapsed, final_value=result['values']['out:r'][0],
         reference_total=sum(t['expected'] for t in tasks), native_verification=native,
         task_manifest_sha256=sha(out / 'task-manifest.json'), task_manifest_nonce=program_nonce,
         binary_sha256=sha(binary), model_semantics_proved=False, external_model_calls=0))
    print('complete', args.leaves, args.replicate, n, len(calls), correct, flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--issuer', type=Path, default=ROOT / 'runs/issuer-template')
    p.add_argument('--binary', type=Path, default=ROOT / 'bin/bridge-envelope')
    p.add_argument('--ietf-archive', type=Path, help='Frozen IETF docket; contains no subsequent client request')
    p.add_argument('--olas-payer',help='Replay all matched on-chain obligations of this payer in the frozen Olas window')
    p.add_argument('--finqa-test', type=Path, help='Pinned public FinQA test JSON')
    p.add_argument('--leaves', type=int, choices=[8, 16, 32, 64], default=2)
    p.add_argument('--agents', type=int, default=8)
    p.add_argument('--topology', choices=['balanced','ladder'], default='balanced')
    p.add_argument('--replicate', type=int, default=0)
    p.add_argument('--retry', action='store_true')
    execute(p.parse_args())
