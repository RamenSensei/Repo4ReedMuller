#!/usr/bin/env python3
"""Find syntactic references between project declarations in lean4export 3.1.
This supplements type checking. Occurrence is not logical indispensability.
The starting expression of each search is a body, not its declared type.
Within bodies we follow both terms and type annotations.
"""
from pathlib import Path
from collections import Counter, deque
import json, hashlib

base = Path(__file__).resolve().parents[1]
summary = json.loads((base/'.check/evidence/summary.json').read_text())
names = {0: ''}
indices = {}
seen = []
kinds = Counter()
axioms = []
opaques = []

body = {}
types = {}
digest = hashlib.sha256()
def require(c, s):
    if not c:
        raise RuntimeError(s)
def project(n):
    return n.startswith('RM.') or n.startswith('_private.RM.')
def record(n):
    if not project(n):
        return 0
    return 1 << indices.setdefault(n,len(indices))

with open(base/'.check/proofs.ndjson','rb') as f:
    for line in f:
        digest.update(line)
        require(b'"isUnsafe":true' not in line and b'"safety":"unsafe"' not in line and
                b'"safety":"partial"' not in line, "Unexpected safety flag in compact stream")
        obj = json.loads(line)
        if 'in' in obj:
            data = obj.get('str',obj.get('num'))
            names[obj['in']] = (names[data['pre']]+'.'+str(data.get('str',data.get('i')))).lstrip('.')
        elif 'ie' in obj:
            num = obj['ie']
            require(num==len(seen),'Expected sequential expression IDs')
            tag = next(t for t in obj if t!='ie')
            kinds[tag]+=1
            r = obj[tag]
            if tag=='const':
                m=record(names[r['name']])
            elif tag=='app':
                m=seen[r['arg']] | seen[r['fn']]
            elif tag in ('lam','forallE','letE'):
                m=seen[r['type']] | seen[r['body']]
                if tag=='letE':
                    m |= seen[r['value']]
            elif tag=='proj':
                m=seen[r['struct']] | record(names[r['typeName']])
            elif tag in ('bvar','sort','natVal','strVal','lit','nat','str'):
                m=0
            else:
                raise RuntimeError('Unknown expression tag '+tag)
            seen.append(m)
        elif 'axiom' in obj:
            axioms.append(names[obj['axiom']['name']])
        elif any(t in obj for t in ('def','thm','opaque')):
            d=next(iter(obj.values()))
            name=names[d['name']]
            if 'opaque' in obj:
                opaques.append(name)
            if project(name):
                types[name]=seen[d['type']]
                body[name]=seen[d['value']]

require(digest.hexdigest()==summary['export_sha256'],'Unrecognized export')
require(sorted(axioms)==sorted(['propext','Quot.sound','Classical.choice']), 'Unexpected axiom list')
require(not set(names.values()).intersection({'sorryAx','Lean.ofReduceBool','Lean.trustCompiler'}),'Unexpected name in export')
decls=list(indices)
def expand(mask):
    while mask:
        bit = mask & -mask
        yield decls[bit.bit_length()-1]
        mask ^= bit
def shortest(start):
    paths={start:[start]}
    q=deque([start])
    while q:
        n=q.popleft()
        for v in sorted(expand(body.get(n,0))):
            if v not in paths:
                paths[v]=paths[n]+[v]
                q.append(v)
    return paths

claims={
    'RM.Explicit.main_theorem': ('RM.paper',[
        'RM.Explicit.power_bound','RM.Explicit.recovery_from_mean','RM.square_all',
        'RM.paper_iff','RM.threshold','RM.transfer_event','RM.central_fibers','RM.square_exterior']),
    'RM.main_theorem': ('RM.paper',[
        'RM.uniform_iff','RM.uniform_scaling','RM.scaling_of_lower','RM.lower_mean',
        'RM.square_all','RM.square_exterior','RM.central_fibers','RM.critical_iid',
        'RM.History.Plan.central_contacts','RM.History.Plan.secure_sequence',
        'RM.History.Guard.Safe.avoid','RM.History.Plan.Secure.rank',
        'RM.History.Plan.Secure.margins','RM.History.Plan.width_terminal',
        'RM.History.Plan.projection','RM.History.Plan.projection_mask',
        'RM.History.Plan.loss_identity','RM.History.Plan.dependency_identity',
        'RM.History.Plan.independent','RM.History.Plan.coupling',
        'RM.History.Plan.shear_certificate','RM.Noise.Test.comparison',
        'RM.Noise.Flags.covariance_bound','RM.Noise.bessel',
        'RM.History.Plan.last_three','RM.History.Contact.window_pair',
        'RM.History.Contact.window_raise','RM.Coarse.Piece.mixture',
        'RM.Coarse.Piece.center_bound','RM.Coarse.Piece.shifted',
        'RM.Signed.finite_comparison','RM.Overlap.second_moment',
        'RM.recovery_from_mean','RM.threshold','RM.budget',
        'RM.transfer_event','RM.transfer_mean','RM.Pivotal.rm_block_pivots',
        'RM.critical_duality','RM.rank_nullity','RM.dim_formula','RM.collision_eq']),
    'RM.lower_mean': ('RM.LowerMean',['RM.square_all','RM.central_fibers','RM.square_exterior']),
    'RM.uniform_scaling': ('RM.UniformScaling',['RM.lower_mean','RM.scaling_of_lower']),
    'RM.ExternalAudit.direct': ('RM.ExternalAudit.goal',['RM.main_theorem']),
    'RM.Specification.full': ('RM.Specification.fails',[
        'RM.main_theorem','RM.Specification.failure','RM.Specification.nullity',
        'RM.Specification.evaluation','RM.ambiguity']),
    'RM.ExternalAudit.erasure14': ('RM.ExternalAudit.er',[
        'RM.conjecture14_proved','RM.uniform_scaling','RM.erasures']),
    'RM.ExternalAudit.erasure16': ('RM.ExternalAudit.er',[
        'RM.conjecture16_proved','RM.uniform_scaling','RM.erasures']),
    'RM.ExternalAudit.interpolation': ('RM.ExternalAudit.lack',[
        'RM.remark15_proved','RM.uniform_scaling']),
    'RM.scaling_of_lower_fibers': ('RM.LowerFibers',[
        'RM.scaling_of_lower','RM.critical_duality','RM.mask_duality',
        'RM.History.Plan.projection','RM.History.Plan.loss_identity',
        'RM.History.Plan.dependency_identity','RM.History.error_scale',
        'RM.Overlap.second_moment','RM.Thinning.rank','RM.Signed.finite_comparison',
        'RM.recovery_from_mean','RM.threshold','RM.budget']),
    'RM.recovery_from_mean': ('RM.Square',[
        'RM.Feasible.feasible','RM.Iso.integrated','RM.Pivotal.mark_bound_rate',
        'RM.Pivotal.rm_block_pivots','RM.transfer_event','RM.transfer_mean']),
    'RM.uniform_iff': ('RM.paper',['RM.collision_eq','RM.rank_nullity','RM.dim_formula']),
    'RM.conditional_scaling': ('RM.MiddleComparison',['RM.critical_middle']),
    'RM.scaling_of_lower': ('RM.LowerMean',['RM.critical_duality']),
    'RM.extended_exterior': ('RM.balance',['RM.critical_trivial','RM.recovery_from_mean'])
}
results={}
for root,(expected,targets) in claims.items():
    path=shortest(root)
    direct=sorted(expand(types[root]))
    require(expected in direct,root+' type lacks '+expected)
    if root in ('RM.main_theorem','RM.lower_mean','RM.uniform_scaling','RM.ExternalAudit.direct'):
        require(direct==[expected],root+' unexpected type references '+str(direct))
    if root=='RM.Explicit.main_theorem':
        require(direct==['RM.Explicit.cutoff','RM.paper'], 'Explicit type dependencies changed')
    if root=='RM.Specification.full':
        require(all(n.startswith('RM.Specification.') for n in direct),'Reused project symbol in full')
    missing=[n for n in targets if n not in path]
    require(not missing,root+' paths missing '+str(missing))
    results[root]=dict(type_constants=direct,body_paths={n:path[n] for n in targets})
print(json.dumps(dict(export_sha256=digest.hexdigest(),expression_count=len(seen),
    expression_kinds=dict(kinds),axioms=sorted(axioms),opaque_names=sorted(opaques),scope='Syntactic body references, including type annotations. No claim of necessity.',
    roots=results),ensure_ascii=False,indent=2,sort_keys=True))
