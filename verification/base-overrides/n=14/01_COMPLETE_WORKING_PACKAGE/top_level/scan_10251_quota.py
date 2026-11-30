from pathlib import Path
from collections import Counter
from functools import lru_cache
import itertools, subprocess, time, os
P=[(9,2),(7,3),(5,4),(3,5),(1,6)]
Q=[(2,4),(0,5)] # Q2,Q3 only; Q1 banned
# surviving mixes hardcoded from equations: x5, q2,q3
mixes=[]
def comp(n,k,p=()):
 if k==1: yield p+(n,);return
 for i in range(n+1): yield from comp(n-i,k-1,p+(i,))
for x in comp(10,5):
 for q2 in range(5):
  q3=4-q2
  if sum(x[i]*P[i][0] for i in range(5))+q2*2==20 and sum(x[i]*P[i][1] for i in range(5))+q2*4+q3*5==75:
   mixes.append((x,q2,q3))
assert len(mixes)==17

def pairings(ms):
 # canonical unordered pair multiset; input sorted tuple type ids even length
 ms=tuple(ms)
 if not ms: return {()}
 a=ms[0];out=set()
 for pos in range(1,len(ms)):
  b=ms[pos]; rest=ms[1:pos]+ms[pos+1:]
  for rr in pairings(rest):
   out.add(tuple(sorted(((min(a,b),max(a,b)),)+rr)))
 return out

def singleton_choices(counts,n=2):
 # unique sorted tuple of n types within counts
 arr=[]
 for i,c in enumerate(counts):arr += [i]*c
 return sorted(set(itertools.combinations(arr,n)))

def configs(x,q2,q3,root):
 # root=0 Q2 or 1 Q3
 qc=[q2,q3]; assert qc[root]>0;qc[root]-=1
 co=[]
 for i,c in enumerate(qc):co += [i]*c
 assert len(co)==3
 co=tuple(sorted(co))
 if root==0: # 4 pairs +2 singles
  singles=singleton_choices(x,2)
  for sg in singles:
   rem=list(x)
   ok=True
   for z in sg:
    rem[z]-=1
    if rem[z]<0:ok=False
   if not ok:continue
   ms=[]
   for i,c in enumerate(rem):ms += [i]*c
   for prs in pairings(tuple(sorted(ms))): yield co,prs,tuple(sorted(sg))
 else:
  ms=[]
  for i,c in enumerate(x):ms += [i]*c
  for prs in pairings(tuple(sorted(ms))):yield co,prs,()

def target(co,prs,sg):
 ts=[]
 # triple class coquad targets finite same Q d2,d3
 for qi in co:ts.append(Q[qi])
 # pair roles subtract one triple
 for a,b in prs:
  for i in (a,b): ts.append((P[i][0],P[i][1]-1))
 # singletons subtract one double
 for i in sg:ts.append((P[i][0]-1,P[i][1]) )
 assert len(ts)==13
 return ','.join(f'{a}:{b}' for a,b in ts)

print('mixes',len(mixes),flush=True)
summary=[]
for mi,(x,q2,q3) in enumerate(mixes):
 # choose a root type that exists; test both, track all configs
 mixalive=True; detail=[]
 # if any occurring root type is universally NO, mix dead
 for root,qc in [(0,q2),(1,q3)]:
  if not qc:continue
  cls='3,2,2,2,2,1,1' if root==0 else '3,2,2,2,2,2'
  c2,c3=(8,21) if root==0 else (10,20)
  cfg=list(configs(x,q2,q3,root)); yes=tm=0; nodesum=0
  for ci,(co,prs,sg) in enumerate(cfg):
   cmd=[os.environ.get('ROOT_QUOTA13',str(Path(__file__).resolve().parent/'root_quota13')),cls,target(co,prs,sg),str(c2),str(c3),'2']
   try:
    p=subprocess.run(cmd,text=True,capture_output=True,timeout=4)
   except subprocess.TimeoutExpired as exc:
    raise SystemExit(f'ROOT_QUOTA13 verification failed: external timeout at mix {mi}, root {root}, config {ci}') from exc
   out=p.stdout.strip();err=p.stderr.strip()
   if p.returncode != 0:
    raise SystemExit(f'ROOT_QUOTA13 verification failed: exit {p.returncode} at mix {mi}, root {root}, config {ci}: {err}')
   if out not in {'YES','NO'}:
    raise SystemExit(f'ROOT_QUOTA13 verification failed: unresolved or malformed output {out!r} at mix {mi}, root {root}, config {ci}')
   if out=='YES':yes+=1
   # parse nodes
   try:nodesum+=int(err.split('nodes=')[1].split()[0])
   except:pass
  universal_no=(yes==0 and tm==0)
  detail.append((root,len(cfg),yes,tm,nodesum,universal_no))
  if universal_no:mixalive=False;break
 print(mi,'x',x,'q2q3',q2,q3,'DEAD' if not mixalive else 'LIVE?',detail,flush=True)
 summary.append((mi,mixalive,detail,x,q2,q3))
print('SUMMARY dead',sum(not z[1] for z in summary),'live',sum(z[1] for z in summary),flush=True)
for z in summary:
 if z[1]:print('LIVE',z,flush=True)
if len(summary)!=17 or any(z[1] for z in summary):
 raise SystemExit('ROOT_QUOTA13 verification failed: not all 17 mixes were excluded')
