#!/usr/bin/env python3
from pathlib import Path
from functools import lru_cache
import argparse,json,subprocess,time
R=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--solver',type=Path,default=R/'root_allowable');args=ap.parse_args();S=str(args.solver.resolve())
yes=json.loads((R/'n12_yes_witnesses.json').read_text()); no=json.loads((R/'n12_no_summary.json').read_text())
def table(name):
 rows=[tuple(map(int,x.split())) for x in (R/name).read_text().splitlines() if x.strip()]
 if len(rows)!=len(set(rows)):raise SystemExit('duplicate local rows: '+name)
 return set(rows)
# Legacy numeric filenames are retained for compatibility, not as row counts.
accepted=table('n12_allowed96.tsv');rejected=table('n12_impossible22.tsv');candidates=table('n12_candidates_118.tsv')
if len(accepted)!=97 or len(rejected)!=23 or len(candidates)!=120:raise SystemExit('unexpected repaired local-domain sizes')
if accepted&rejected or accepted|rejected!=candidates:raise SystemExit('local candidate partition mismatch')
if {tuple(x['type']) for x in yes}!=accepted or len(yes)!=len(accepted):raise SystemExit('YES coverage mismatch')
if {tuple(x['type']) for x in no}!=rejected or len(no)!=len(rejected):raise SystemExit('NO coverage mismatch')
if (7,8,4,0) not in accepted or (12,1,5,1) not in rejected:raise SystemExit('missing repaired local types')
@lru_cache(None)
def canon_cycle(s):
 s=tuple(s);n=len(s);cand=[]
 for q in (s,s[::-1]):cand += [q[i:]+q[:i] for i in range(n)]
 return min(cand)
@lru_cache(None)
def cyclic_reps(a):
 cnt={i+1:a[i] for i in range(4)};cur=[];ans=set();n=sum(a)
 def rec():
  if len(cur)==n:ans.add(canon_cycle(tuple(cur)));return
  for g in range(1,5):
   if cnt[g]:cnt[g]-=1;cur.append(g);rec();cur.pop();cnt[g]+=1
 rec();return tuple(sorted(ans))
def jobs_for(t):
 out=[]
 for a2 in range(t[0]+1):
  for a3 in range(t[1]+1):
   for a4 in range(t[2]+1):
    for a5 in range(t[3]+1):
     a=(a2,a3,a4,a5)
     if a2+2*a3+3*a4+4*a5!=10:continue
     r=tuple(t[i]-a[i] for i in range(4))
     for seq in cyclic_reps(a):out.append((seq,r))
 return out
def run(cmd,expect):
 q=subprocess.run(cmd,capture_output=True,text=True)
 if q.returncode!=expect: raise SystemExit(f'bad rc {q.returncode} expected {expect}: {cmd}\n{q.stdout}\n{q.stderr}')
 return q.stdout.splitlines()[0]
st=time.time();
for x in yes:
 t=tuple(x['type'])
 if x['mode']=='rooted':
  a=tuple(x['seq'].count(k) for k in range(1,5))
  if sum(x['seq'])!=10 or any(t[i]!=a[i]+x['r'][i] for i in range(4)):raise SystemExit('invalid rooted YES partition')
  cmd=[S,'10',','.join(map(str,x['seq'])),*map(str,x['r'])]
 else: cmd=[S,'11',','.join(map(str,x['groups'])),*map(str,x['r'])]
 if not run(cmd,0).startswith('YES '):raise SystemExit('missing YES')
no_jobs=0
for x in no:
 t=tuple(x['type']); jobs=jobs_for(t); assert len(jobs)==x['jobs']
 for seq,r in jobs:
  if not run([S,'10',','.join(map(str,seq)),*map(str,r)],1).startswith('NO '):raise SystemExit('missing NO')
  no_jobs+=1
print(f'N12_LOCAL_CLASSIFICATION=PASSED candidates={len(yes)+len(no)} YES={len(yes)} NO={len(no)} no_root_jobs={no_jobs} sec={time.time()-st:.3f}')
