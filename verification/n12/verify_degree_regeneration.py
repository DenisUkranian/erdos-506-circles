#!/usr/bin/env python3
import sys
sys.dont_write_bytecode=True
if not __debug__: raise SystemExit("Proof checks require Python assertions enabled")
from pathlib import Path
import importlib.util,json,tempfile
R=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('e',R/'degree/enumerate_degree_cases_exact.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
profiles=[]
for ln in (R/'degree/profiles25.tsv').read_text().splitlines():
 if ln.strip() and not ln.startswith('#'):
  v=list(map(int,ln.split()));profiles.append((v[0],tuple(v[1:])))
allowed=[tuple(map(int,x.split())) for x in (R/'local/n12_allowed96.tsv').read_text().splitlines() if x.strip()]
summary=[]
for B,p in profiles:
 reps=range(3) if p[3]==2 else range(1);counts=[]
 for rep in reps:
  H=m.high(12,p[3],rep);C,M=m.enumerate_cases(12,p,H,allowed);stem=f'B{B}_b3{p[0]}_b4{p[1]}_k{p[2]}_h{p[3]}_r{rep}'
  lines=['n\tb3\tb4\tb5\tb6\trep\t'+'\t'.join(f'd{i}' for i in range(12))]+['\t'.join(map(str,[12,*p,rep,*d])) for d in C]
  assert (R/'degree/degree_tables'/(stem+'.tsv')).read_text()=='\n'.join(lines)+'\n'
  old=json.loads((R/'degree/degree_tables'/(stem+'.json')).read_text())
  def norm(x):
   if isinstance(x,dict):return {k:norm(v) for k,v in x.items() if k!='seconds'}
   if isinstance(x,(list,tuple)):return [norm(v) for v in x]
   return x
  assert norm(old)==norm(M),(stem,norm(old),norm(M))
  counts.append(len(C))
 summary.append({'B':B,'profile':list(p),'vectors_by_rep':counts,'total':sum(counts)})
assert summary==json.loads((R/'degree/PROFILE_SUMMARY_REBUILT.json').read_text())
assert sum(x['total'] for x in summary)==37850
assert sum(bool(x['total']) for x in summary)==18
print('N12_DEGREE_REGENERATION=PASSED profiles=25 nonempty_profiles=18 total_vectors=37850 general_vectors=37840 special_vectors=10')
