#!/usr/bin/env python3
"""Fresh project build, theorem dependency export and negative tests.
Run with lake env python3 verification/verify.py. See README for the two binaries.
"""
from pathlib import Path
import concurrent.futures, hashlib, json, os, re, shutil, subprocess
root = Path(__file__).resolve().parents[1]
os.chdir(root)
ev = root / '.check' / 'evidence'
ev.mkdir(parents=True,exist_ok=True)
(ev/'summary.json').unlink(missing_ok=True)
stage = root / '.check'
stage.mkdir(exist_ok=True)
(stage / 'RM').mkdir(exist_ok=True)
for path in list((stage / 'RM').glob('*.olean*')) + list(stage.glob('RM.olean*')):
    path.unlink()

def check(test, why):
    if not test:
        raise RuntimeError(why)
def digest(p):
    with open(p, 'rb') as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()
def exe(name):
    x = shutil.which(os.environ.get(name.upper(), name))
    check(x, 'Executable unavailable: ' + name)
    return str(Path(x).absolute())
exporter = exe('lean4export')
nanoda = exe('nanoda_bin')
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '3'
paths = [Path(i).resolve() for i in env.get('LEAN_PATH','').split(os.pathsep) if i]
paths = [p for p in paths if p not in (root, stage, root/'.lake/build/lib/lean')]
env['LEAN_PATH'] = os.pathsep.join(map(str, [stage] + paths))
def capture(args, output=None, expected=0, **kwargs):
    r = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, **kwargs)
    out = r.stdout.decode('utf-8', 'replace')
    if output:
        clean = out.replace(str(root) + os.sep,'').replace(str(Path.home()),'<HOME>')
        (ev/output).write_text(clean)
    check(r.returncode == expected, str(args[:5])+' exit '+str(r.returncode)+'\n'+out[-2500:])
    return out

sources = [Path('RM.lean')] + sorted(Path('RM').glob('*.lean'))
mods = {str(f.with_suffix('')).replace('/', '.'):f for f in sources}
deps = {}
for m, f in mods.items():
    text = f.read_text()
    bad = re.findall(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|set_option|implemented_by|native_decide|extern|opaque|elab|macro|syntax|run_tac)\b',text)
    check(not bad, str(f)+' rejected tokens '+str(bad))
    imports = re.findall(r'^import\s+(\S+)',text,re.M)
    check(all(i in mods or i.startswith('Mathlib.') for i in imports), 'imports: '+str(f))
    deps[m] = set(imports) & set(mods)
def closure(m, found):
    if m not in found:
        found.add(m)
        for i in deps[m]: closure(i,found)
active=set()
closure('RM',active)
check(active==set(mods),'Unreachable source: '+str(set(mods)-active))
ver = capture(['lean','--version']).strip()
check('version 4.33.1,' in ver,ver)
print(ver,flush=True)
files = sources+[Path('verification/Inventory.lean'),Path('lakefile.toml'),Path('lean-toolchain'),Path('lake-manifest.json'),
                 Path('verification/verify.py'),Path('verification/nanoda.json')]
sha={str(f):digest(f) for f in files}
(ev/'sources.sha256').write_text(''.join(f'{v}  {k}\n' for k,v in sorted(sha.items())))
built = set()
def build(m):
    f=mods[m]
    return capture(['lean','-DwarningAsError=true','-o',str(stage / f.with_suffix('.olean')),str(f)])
with (ev/'build.log').open('w') as log, concurrent.futures.ThreadPoolExecutor(3) as pool:
    log.write(ver+'\n')
    while len(built)<len(mods):
        batch=sorted(m for m in set(mods)-built if deps[m] <= built)
        check(batch,'Import cycle')
        print('Building',*batch,flush=True)
        for m,out in zip(batch,pool.map(build,batch)):
            log.write(out+m+'  OK\n')
            log.flush()
            built.add(m)
check(all(digest(k)==v for k,v in sha.items()),'Source changed during build')
print('Replaying project modules',flush=True)
replay=capture(['leanchecker','-v','RM'],'leanchecker.log')
names=set(re.findall(r'^replaying (\S+)',replay,re.M))
check(names==set(mods),'Replay coverage '+repr(names^set(mods)))
inventory=capture(['lean','verification/Inventory.lean'])
roots=sorted(set(s.removeprefix('THM ') for s in inventory.splitlines() if s.startswith('THM RM.')))
required={'RM.Explicit.main_theorem','RM.Explicit.recovery_from_mean','RM.Explicit.power_bound','RM.ExternalAudit.direct','RM.ExternalAudit.strict_feasibility','RM.Specification.full',
          'RM.lower_mean','RM.square_all','RM.central_fibers','RM.uniform_scaling','RM.main_theorem','RM.conjecture14_proved','RM.conjecture16_proved','RM.remark15_proved','RM.History.Plan.central_contacts','RM.History.Plan.last_three','RM.History.Plan.coupling','RM.Noise.Test.comparison','RM.Coarse.Piece.shifted','RM.square_exterior','RM.Coarse.Piece.mixture',
          'RM.History.Plan.projection','RM.History.Plan.loss_identity',
          'RM.History.Plan.dependency_identity','RM.History.error_scale','RM.History.frame_sizes',
          'RM.extended_exterior','RM.scaling_of_lower','RM.lower_nonempty','RM.mask_duality',
          'RM.critical_duality','RM.scaling_of_lower_fibers','RM.Posterior.compatible_card',
          'RM.Posterior.decode_optimal','RM.Posterior.paper_risk','RM.conditional_scaling','RM.exterior','RM.recovery_from_mean','RM.threshold',
          'RM.uniform_iff','RM.scaling_of_fibers','RM.middle_nonempty','RM.fixed_bad',
          'RM.erasures','RM.conjecture14','RM.remark15','RM.conjecture16',
          'RM.Iso.discard','RM.History.Plan.projection_mask','RM.Overlap.second_moment'}
check(required<=set(roots),'Missing roots '+str(required-set(roots)))
(ev/'roots.txt').write_text(''.join(x+'\n' for x in roots))
audit = stage/'Axioms.lean'
audit.write_text('import RM\n'+''.join('#print axioms '+n+'\n' for n in roots))
ax=capture(['lean',str(audit)],'axioms.log')
allowed={'propext','Classical.choice','Quot.sound'}
axnames=set(re.findall(r"'(RM\.\S+)' (?:depends on axioms|does not depend on any axioms)",ax))
check(axnames==set(roots),'Axiom audit coverage: '+str(axnames^set(roots)))
for row in re.findall(r'depends on axioms:\s*\[([^]]*)\]',ax):
    check({x.strip() for x in row.split(',')}<=allowed, row)
check(not re.search('sorryAx|trustCompiler|ofReduceBool|ofReduceNat',ax), 'Disallowed proof dependency')
types=stage/'Interface.lean'
types.write_text('import RM\nexample : RM.LowerMean := RM.lower_mean\n'
    'example : RM.UniformScaling := RM.uniform_scaling\n'
    'example : RM.ExternalAudit.goal := RM.main_theorem\n'+''.join('#print '+n+'\n' for n in
   ['RM.Explicit.cutoff','RM.Bit','RM.Point','RM.Index','RM.Message','RM.eval','RM.test','RM.N','RM.K','RM.defect','RM.mass','RM.fixed','RM.iid',
    'RM.fail','RM.obsRank','RM.receivedCollision','RM.bec','RM.paper','RM.ExternalAudit.goal','RM.Specification.f','RM.Specification.vanish','RM.Specification.fails','RM.Square','RM.AtOrder','RM.UniformScaling','RM.MiddleComparison',
    'RM.LowerMean','RM.LowerFibers','RM.Posterior.risk','RM.Posterior.conditionalError',
    'RM.ComparisonInput','RM.FiberComparison','RM.FiberInput','RM.History.Plan','RM.History.Plan.fiberContact',
    'RM.History.LocalData','RM.Signed.ThreePoints'])+''.join('#check '+n+'\n' for n in sorted(required)))
capture(['lean',str(types)],'interface.log')
print('Exporting',len(roots),'public theorem roots',flush=True)
nd=stage/'proofs.ndjson'
with nd.open('wb') as stream:
    subprocess.run([exporter,'RM','--',*roots],stdout=stream,env=env,check=True)
cfg=json.loads(Path('verification/nanoda.json').read_text())
check(cfg['unpermitted_axiom_hard_error'] and set(cfg['permitted_axioms'])==allowed and
      not cfg.get('unsafe_permit_all_axioms',False),'Verifier configuration')
with nd.open('rb') as f:
    meta=json.loads(f.readline())['meta']
check(meta['lean']['version']=='4.33.1','Export version')
with nd.open('rb') as f:
    positive=capture([nanoda,'verification/nanoda.json'],'nanoda.log',stdin=f)
check(re.search(r'Checked \d+ declarations with no errors',positive),'No success marker')
print(positive.splitlines()[-1],flush=True)
# Two independent failure controls. Neither is imported by the proof.
neg=stage/'NoPremise.lean'
neg.write_text('import RM\nexample : RM.UniformScaling := RM.conditional_scaling\n')
rejected=capture(['lean',str(neg)],'negative-lean.log',expected=1)
check('type mismatch' in rejected.lower() and 'RM.MiddleComparison' in rejected,
      'The missing-premise control failed for another reason')
print('Testing an altered proof term',flush=True)
broken=stage/'broken.ndjson'
names={0:''}
found=set()
changes=0
with nd.open('rb') as src,broken.open('wb') as dest:
    for number,line in enumerate(src,1):
        if line.startswith(b'{"in":'):
            row=json.loads(line)
            if 'str' in row:
                s=row['str']
                names[row['in']]=(names.get(s['pre'],'?')+'.'+s['str']).lstrip('.')
        elif line.startswith(b'{"thm":'):
            row=json.loads(line)
            thm=row['thm']
            nm=names.get(thm['name'])
            if nm in roots: found.add(nm)
            if nm=='RM.main_theorem':
                check(thm['type']!=thm['value'],'Identical type and value')
                mutation=dict(name=nm, line=number, old_value=thm['value'], new_value=thm['type'])
                thm['value']=thm['type']
                changes+=1
                line=(json.dumps(row,separators=(',',':'))+'\n').encode()
        dest.write(line)
check(found==set(roots),'Missing export(s): '+repr(set(roots)-found))
check(changes==1,'Negative mutation count')
from itertools import zip_longest
with nd.open('rb') as a, broken.open('rb') as b:
    diff=[n for n,(x,y) in enumerate(zip_longest(a,b),1) if x!=y]
check(diff==[mutation['line']],'Unexpected difference in negative control')
mutation.update(different_lines=diff,broken_sha256=digest(broken),original_sha256=digest(nd))
(ev/'mutation.json').write_text(json.dumps(mutation,indent=2)+'\n')
with broken.open('rb') as stream:
    r=subprocess.run([nanoda,'verification/nanoda.json'],stdin=stream,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
msg=r.stdout.decode('utf-8','replace')
(ev/'negative-nanoda.log').write_text(msg)
check(r.returncode!=0 and 'no errors' not in msg and 'assertion failed: self.def_eq(u, v)' in msg,
      'Unexpected negative control output: '+msg[-1200:])
check(all(digest(k)==v for k,v in sha.items()),'Source changed during verification')
info=dict(lean=ver,modules=len(built),public_theorem_roots=len(roots),roots_exported=len(found),
          nanoda_checked=int(re.search(r'Checked (\d+) declarations',positive)[1]),
          export_sha256=digest(nd),export_bytes=nd.stat().st_size,
          exporter_sha256=digest(exporter),nanoda_sha256=digest(nanoda),metadata=meta,
          negative_lean_exit=1,negative_nanoda_exit=r.returncode,axioms_allowed=sorted(allowed),
          theorem_status='unconditional',main='RM.main_theorem',
          selected_checked_declarations=['RM.Explicit.main_theorem', 'RM.lower_mean', 'RM.square_all', 'RM.central_fibers', 'RM.uniform_scaling', 'RM.main_theorem', 'RM.conjecture14_proved', 'RM.conjecture16_proved', 'RM.remark15_proved', 'RM.History.Plan.central_contacts', 'RM.History.Plan.last_three', 'RM.History.Plan.coupling', 'RM.Noise.Test.comparison', 'RM.Coarse.Piece.shifted', 'RM.square_exterior', 'RM.Coarse.Piece.mixture']+['RM.threshold','RM.recovery_from_mean','RM.extended_exterior',
                                        'RM.mask_duality','RM.critical_duality','RM.lower_nonempty'])
(ev/'summary.json').write_text(json.dumps(info,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(info,indent=2,ensure_ascii=False))
