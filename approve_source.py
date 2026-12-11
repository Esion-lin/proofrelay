"""One-time local source approval. Caller selects the source/IR to authorize.
The resulting descriptor is not self-authenticating: keep it in verifier-owned storage.
"""
from pathlib import Path
import argparse,json
from validate_conversion import validate,strict_object

def approve(source,ir):
 checked=validate(source,ir);c=json.loads(Path(ir).read_text(),object_pairs_hook=strict_object);f=c['instructions'][0]['fields']
 return dict(version='ProofRelay/SourceApproval/v1',program_root=c['root'],source_sha256=checked['source_sha256'],adapter=c['adapter'],coverage_mode=c.get('coverage_mode','exact_once'),required_roles=c['required_roles'],root_role=f[2],root_kind=f[1],root_sku=f[3],instructions=checked['instructions'],independent_structure_validation=True,scope='one-time program approval; session, keys and final claim require separate caller approval')
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('ir',type=Path);p.add_argument('--output',type=Path,required=True);a=p.parse_args();d=approve(a.source,a.ir)
 with a.output.open('x')as f:json.dump(d,f,indent=2);f.write('\n')
 print('source descriptor written to verifier-owned output')
