#!/usr/bin/env python3
import sys
sys.dont_write_bytecode=True
from pathlib import Path
import importlib.util,json
R=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('e',R/'enumerate_degree_cases_exact.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
profiles=[]
for ln in (R/'profiles25.tsv').read_text().splitlines():
 if ln.strip() and not ln.startswith('#'):
  v=list(map(int,ln.split()));profiles.append((v[0],tuple(v[1:])))
allowed=[tuple(map(int,x.split())) for x in (R.parent/'local/n12_allowed96.tsv').read_text().splitlines() if x.strip()]
out=R/'degree_tables';out.mkdir(exist_ok=True)
summary=[]
for B,p in profiles:
 reps=range(3) if p[3]==2 else range(1)
 counts=[]
 for rep in reps:
  H=m.high(12,p[3],rep);C,M=m.enumerate_cases(12,p,H,allowed)
  stem=f'B{B}_b3{p[0]}_b4{p[1]}_k{p[2]}_h{p[3]}_r{rep}'
  lines=['n\tb3\tb4\tb5\tb6\trep\t'+'\t'.join(f'd{i}' for i in range(12))]+['\t'.join(map(str,[12,*p,rep,*d])) for d in C]
  (out/(stem+'.tsv')).write_text('\n'.join(lines)+'\n');(out/(stem+'.json')).write_text(json.dumps(M,indent=2)+'\n');counts.append(len(C))
 summary.append({'B':B,'profile':p,'vectors_by_rep':counts,'total':sum(counts)})
(R/'PROFILE_SUMMARY_REBUILT.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
