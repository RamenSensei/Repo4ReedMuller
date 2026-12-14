#!/usr/bin/env python3
"""Check that the exact main proof term rejects six near-miss targets.
Run with Lean 4.33.1 and the freshly built modules first on LEAN_PATH.
A weaker claim may be provable by a new argument. We only test direct typing.
"""
from pathlib import Path
import subprocess, re, json, hashlib
root=Path(__file__).resolve().parents[2]
src=(root/'RM/ExternalAudit.lean').read_text()
a=src.index('def goal : Prop')
b=src.index('theorem square',a)
prefix=src[:a].replace('namespace RM.ExternalAudit','namespace StatementTest')
body=src[a:b]
tests=[
 ('orderRange','r ≤ m →','r < m →'),
 ('integerDivision','(k:ℝ) / (n:ℝ)','((k / n:ℕ):ℝ)'),
 ('tailExponent','4973:ℝ','4972:ℝ'),
 ('rounding','Nat.ceil','Nat.floor'),
 ('strictGap','R+ε ≤ p','R+ε < p'),
 ('meanExponent','/1000000)','/10000000)'),
]
source=prefix+body+'example : goal := RM.main_theorem\n'
items=[]
for name,old,new in tests:
    if body.count(old)!=1:
        raise RuntimeError('Unexpected template for '+name)
    source+=body.replace('def goal ', 'def '+name+' ').replace(old,new)
    line=source.count('\n')+1
    source+='example : '+name+' := RM.main_theorem\n'
    items.append(dict(name=name,old=old,new=new,probe_line=line))
source+='end StatementTest\nend\n'
result=subprocess.run(['lean','-DwarningAsError=true','--stdin'],input=source, text=True,
                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
out=result.stdout
def require(cond):
    if not cond:
        raise RuntimeError(out)
errors=list(re.finditer(r'^.*?:(\d+):\d+: error: (.+)$',out,re.M))
require(result.returncode==1 and len(errors)==len(tests) and out.count('error:')==len(tests))
for i,(m,item) in enumerate(zip(errors,items)):
    msg=out[m.start():errors[i+1].start() if i+1<len(errors) else len(out)]
    require(int(m[1])==item['probe_line'] and 'type mismatch' in m[2].lower())
    require('RM.main_theorem' in msg and item['name'] in msg)
    item['diagnostic']=msg.strip()
print(json.dumps(dict(baseline_accepted=True,mutated_targets_rejected=len(tests),
  input_sha256=hashlib.sha256(source.encode()).hexdigest(),exit=result.returncode,results=items),
  indent=2,ensure_ascii=False))
