"""Independent structural translation validator. Does not call the Rust converter.
It checks every source node against its target row, detects aliasing/unreachable rows,
and delegates only the field hash/Merkle root calculation to the cryptographic binary.
"""
from pathlib import Path
import argparse, hashlib, json, subprocess
R = Path(__file__).resolve().parent
B = R / 'bin/bridge-envelope'

def strict_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError('duplicate JSON key')
        result[key] = value
    return result

def validate(source, compiled, check_hash=True):
    c = json.loads(Path(source).read_text(), object_pairs_hook=strict_object)
    ir = json.loads(Path(compiled).read_text(), object_pairs_hook=strict_object)

    def exact(v, keys):
        if set(v) != set(keys):
            raise ValueError('schema fields')
    exact(c, ('version', 'adapter', 'required_roles', 'body'))
    exact(ir, ('version', 'source_sha256', 'adapter', 'required_roles', 'root', 'instructions', 'paths') + (('context_version','coverage_mode') if ir.get('version')=='ProofRelay/IR/v2' else ()))
    if not isinstance(ir['instructions'], list) or not 0 < len(ir['instructions']) <= 256:
        raise ValueError('instruction count')
    if c['version'] not in ['ProofRelay/Flow/v1','ProofRelay/Flow/v2']:
        raise ValueError('translation condition failed at validator source line 12')
    if ir['version'] not in ['ProofRelay/IR/v1','ProofRelay/IR/v2']:
        raise ValueError('translation condition failed at validator source line 12')
    mode='at_least' if c['version']=='ProofRelay/Flow/v2' else 'exact_once'
    if ir['version']=='ProofRelay/IR/v2':
        if type(ir['context_version']) is not int or ir['context_version']!=7 or ir['coverage_mode']!=mode:
            raise ValueError('source goal/context version mismatch')
    elif mode!='exact_once':
        raise ValueError('new source goal requires new signed context')
    if not ir['adapter'] == c['adapter']:
        raise ValueError('translation condition failed at validator source line 12')
    if not ir['required_roles'] == c['required_roles']:
        raise ValueError('translation condition failed at validator source line 12')
    profile = {'sum': 0, 'minimum': 1}[c['adapter']]
    used = set()
    leaf_roles = []
    required = c['required_roles']
    if not (type(required) is int and 0 <= required <= 65535):
        raise ValueError('translation condition failed at validator source line 13')

    def visit(node, pc, path, right=False):
        if type(pc) is not int or not 0 <= pc < len(ir['instructions']):
            raise ValueError('program counter range')
        if pc in used:
            raise ValueError('instruction alias/cycle')
        used.add(pc)
        entry = ir['instructions'][pc]
        exact(entry, ('source_path', 'fields'))
        if not entry['source_path'] == path:
            raise ValueError('translation condition failed at validator source line 16')
        f = entry['fields']
        if not (len(f) == 17 and all((type(n) is int and 0 <= n < 2 ** 64 for n in f))):
            raise ValueError('translation condition failed at validator source line 16')
        if not (f[0] == pc and f[16] == profile):
            raise ValueError('translation condition failed at validator source line 16')
        if node['kind'] == 'call':
            exact(node, ('kind', 'agent', 'sku', 'optional', 'max_retries'))
            role = node['agent']
            sku = node['sku']
            opt = node['optional']
            retry = node['max_retries']
            if not (type(role) is int and 0 <= role < 16 and (type(sku) is int) and (0 <= sku < 4) and (type(opt) is bool) and (not opt or right) and (type(retry) is int) and (0 <= retry <= 3)):
                raise ValueError('translation condition failed at validator source line 18')
            if not (f[:6] == [pc, 0, role, sku, int(opt), retry] and f[6:16] == [0] * 10):
                raise ValueError('translation condition failed at validator source line 19')
            leaf_roles.append(role)
            if profile:
                if not not opt:
                    raise ValueError('translation condition failed at validator source line 20')
            return {'kind': 'call', 'agent': role, 'sku': sku, 'optional': opt, 'max_retries': retry}
        if not node['kind'] == 'fork':
            raise ValueError('translation condition failed at validator source line 22')
        exact(node, ('kind', 'agent', 'left', 'right'))
        role = node['agent']
        if not (type(role) is int and 0 <= role < 16):
            raise ValueError('translation condition failed at validator source line 22')
        if not f[:6] == [pc, 1, role, 0, 0, 0]:
            raise ValueError('translation condition failed at validator source line 22')
        left = visit(node['left'], f[6], path + '/left')
        right_node = visit(node['right'], f[7], path + '/right', True)

        def desc(n):
            return [int(n['kind'] == 'fork'), n['agent'], int(n.get('optional', False)), n.get('sku', 0)]
        (a, b) = (desc(left), desc(right_node))
        if not f[8:16] == [a[0], b[0], a[1], b[1], a[2], b[2], a[3], b[3]]:
            raise ValueError('translation condition failed at validator source line 25')
        return {'kind': 'fork', 'agent': role, 'left': left, 'right': right_node}
    body = visit(c['body'], 0, 'body')
    if not (used == set(range(len(ir['instructions']))) and len(used) <= 256):
        raise ValueError('translation condition failed at validator source line 27')
    roles = 0
    for role in leaf_roles:
        roles |= 1 << role
    if not required & ~roles == 0:
        raise ValueError('translation condition failed at validator source line 30')
    if profile:
        if not (len(set(leaf_roles)) == len(leaf_roles) and required == roles):
            raise ValueError('translation condition failed at validator source line 31')
    canonical = {'version': c['version'], 'adapter': c['adapter'], 'required_roles': required, 'body': body}
    digest = hashlib.sha256(json.dumps(canonical, ensure_ascii=False, separators=(',', ':')).encode()).hexdigest()
    if not digest == ir['source_sha256']:
        raise ValueError('translation condition failed at validator source line 32')
    if check_hash:
        root = subprocess.check_output([str(B), 'program-root', str(compiled)], text=True).strip()
        if not root == ir['root']:
            raise ValueError('translation condition failed at validator source line 34')
    return dict(status='pass', source_sha256=digest, instructions=len(used), adapter=c['adapter'], source_subset='typed binary fork/join, bounded retries, optional right leaves', independent_structure_checker=True, cryptographic_hash_checker='Rust field-hash implementation', arbitrary_python_conversion=False)
if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('source', type=Path)
    p.add_argument('compiled', type=Path)
    a = p.parse_args()
    print(json.dumps(validate(a.source, a.compiled), indent=2))
