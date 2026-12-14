#!/usr/bin/env python3
"""Check the three finite and three sequence-level corollaries in a separate workspace.
Run after verify.py, with the freshly built RM files on LEAN_PATH.
"""
import json, tempfile, subprocess, hashlib, shutil, os, re
from pathlib import Path
src=Path(__file__).resolve().parent
os.chdir(src)
env=os.environ.copy()
env['LEAN_NUM_THREADS']='2'
roots=['Limits.conjecture14','Limits.conjecture16','Limits.remark15','Limits.finite14','Limits.finite15','Limits.finite16']
config=json.loads((src.parent/'nanoda.json').read_text())
allowed={'propext','Quot.sound','Classical.choice'}
def require(test,reason):
    if not test: raise RuntimeError(reason)
require(set(config['permitted_axioms'])==allowed and config['unpermitted_axiom_hard_error']
        and not config.get('unsafe_permit_all_axioms',False),'Axiom policy')
config['pp_declars']=roots
def exe(t):
    x=shutil.which(os.environ.get(t.upper(),t))
    require(x,'Executable not found '+t)
    return x
def capture(args,**kw):
    p=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,**kw)
    require(p.returncode==0,p.stdout[-2000:])
    return p.stdout
def digest(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for chunk in iter(lambda:f.read(1048576),b''): h.update(chunk)
    return h.hexdigest()
with tempfile.TemporaryDirectory() as t:
    env['LEAN_PATH']=t+os.pathsep+env['LEAN_PATH']
    t=Path(t)
    info={'source_sha256':digest('Limits.lean'),'lean':capture(['lean','--version']).strip()}
    info['axioms']=s=capture(['lean','-DwarningAsError=true','-o',str(t/'Limits.olean'),'Limits.lean'])
    require(set(re.findall(r"'(Limits\.\w+)' depends on axioms:",s))==set(roots),s)
    for row in re.findall(r'depends on axioms: \[([^]]*)\]',s):
        require(set(row.split(', '))<=allowed,row)
    info['leanchecker']=capture(['leanchecker','-v','Limits'])
    require('replaying Limits' in info['leanchecker'],'No module replay')
    nd=t/'limits.ndjson'
    with nd.open('wb') as f:
        subprocess.run([exe('lean4export'),'Limits','--',*roots],env=env,stdout=f,check=True)
    info['export_sha256']=digest(nd)
    info['export_bytes']=nd.stat().st_size
    (t/'config.json').write_text(json.dumps(config))
    with nd.open('rb') as f:
        info['nanoda']=s=capture([exe('nanoda_bin'),str(t/'config.json')],stdin=f)
    for root in roots: require('theorem '+root in s,'Missing '+root)
    require({n.removesuffix('.{u}') for n in re.findall(r'^axiom (\S+)',s,re.M)}==allowed,s[-900:])
    result=re.search(r'Checked (\d+) declarations with no errors',s)
    require(result,s[-900:])
    info['declarations']=int(result[1])
    require(info['source_sha256']==digest('Limits.lean'),'Source changed')
    print(json.dumps(info,ensure_ascii=False,indent=2))
