#!/usr/bin/env python3
"""Rebuild all B81 local degree tables, including pair-slack exclusions."""
from pathlib import Path
import hashlib,importlib.util,json
if not __debug__:raise SystemExit('Optimized Python execution is unsupported')
W=Path(__file__).resolve().parents[1];R=W/'fresh/B81';O=W/'results/B81';O.mkdir(parents=True,exist_ok=True)
spec=importlib.util.spec_from_file_location('degree',R/'lower/enumerate_degree_cases_exact.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
a=[tuple(map(int,z.split())) for z in (R/'lower/allowed214.tsv').read_text().splitlines() if z.strip()]
summary=[]
for k in range(7,14):
 prof=(18+2*k,62-3*k,k,1);c,meta=m.enumerate_cases(13,prof,m.high(13,1,0),a)
 s=sorted({tuple(sorted(d[:6]))+tuple(sorted(d[6:])) for d in c})
 positive=[d for d in s if k*(k-1)>=sum(x*(x-1)//2 for x in d)]
 p=R/f'lower/B81_k{k}_sym.tsv' if k<=10 else (next((R/'nested').rglob(f'B81_k{k}_sym.tsv')) if k<=12 else None)
 if p:
  old=[tuple(map(int,z.split()))[-13:] for z in p.read_text().splitlines()[1:] if z.strip()]
  assert (s if k<=10 else positive)==old,(k,len(s),len(positive),len(old))
 lines=['n\tb3\tb4\tb5\tb6\trep\t'+'\t'.join('d'+str(i) for i in range(13))]+['\t'.join(map(str,[13,*prof,0,*d])) for d in s]
 out=O/f'B81_k{k}_sym.tsv';out.write_text('\n'.join(lines)+'\n')
 summary.append({'k':k,'raw':len(c),'sym':len(s),'negative_pair_slack':len(s)-len(positive),'nonnegative_pair_slack':len(positive),'matched_retained_table':bool(p),'retained_table_prefiltered_negative_slack':k in(11,12),'meta':meta,'table_sha256':hashlib.sha256(out.read_bytes()).hexdigest()})
 print(k,len(c),len(s),len(positive),flush=True)
(O/'degree-regeneration.json').write_text(json.dumps(summary,indent=2)+'\n')
