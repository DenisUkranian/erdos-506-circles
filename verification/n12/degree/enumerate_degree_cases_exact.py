#!/usr/bin/env python3
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import argparse,json,time
@lru_cache(None)
def three_reps(n):
 def canon(c):
  z=[]
  for p in permutations(range(3)):
   q=[0]*8
   for m,a in enumerate(c):
    nm=sum(1<<p[i] for i in range(3) if m>>i&1);q[nm]=a
   z.append(tuple(q))
  return min(z)
 seen=set()
 for abc in range(3):
  for ab in range(3):
   for ac in range(3):
    for bc in range(3):
     if max(abc+ab,abc+ac,abc+bc)>2:continue
     a=6-abc-ab-ac;b=6-abc-ab-bc;c=6-abc-ac-bc;o=n-(abc+ab+ac+bc+a+b+c)
     if min(a,b,c,o)<0:continue
     seen.add(canon((o,a,b,ab,c,ac,bc,abc)))
 reps=[]
 for c in sorted(seen):
  H=[[],[],[]];x=0
  for m,a in enumerate(c):
   for _ in range(a):
    for j in range(3):
     if m>>j&1:H[j].append(x)
    x+=1
  reps.append(tuple(tuple(y) for y in H))
 return tuple(reps)
def high(n,b6,rep):
 if b6==0:return ()
 if b6==1:return (tuple(range(6)),)
 if b6==2:
  A=tuple(range(6));B=tuple(range(6,12)) if rep==0 else tuple(range(rep))+tuple(range(6,12-rep));return A,B
 if b6==3:return three_reps(n)[rep]
 raise NotImplementedError
def enumerate_cases(n,prof,H,allowed):
 st=time.time();b3,b4,b5,b6=prof;inc=3*b3+4*b4+5*b5+6*b6
 if n==13:
  slack=3*(inc-286)
  def tau(r):d3,d4,d5,d6=r;return d3-d5-2*d6-3+2*d3+3*d4+4*d5+5*d6-60-3
 elif n==12:
  # The simplicial row (7,8,4,0) has sum 19, not 20.
  # Nonnegative local defect: tau = 3*sum(row)-57.
  # Summing over all n points gives 3*inc-57*n exactly.
  slack=3*inc-57*n
  def tau(r):return 3*sum(r)-57
 target=(3*b3,4*b4,5*b5,slack);Hs=[set(x) for x in H];atoms=defaultdict(list)
 for p in range(n):atoms[sum(1<<i for i,h in enumerate(Hs) if p in h)].append(p)
 items=sorted(atoms.items());opts={}
 for m,pts in items:
  z=m.bit_count();opts[m]=sorted((r[0],r[1],r[2],tau(r)) for r in allowed if r[3]==z and all(r[j]<=prof[j] for j in range(4)) and 0<=tau(r)<=slack)
 @lru_cache(None)
 def astates(m,size):
  rows=opts[m];ans=set()
  def rec(start,left,a,b,c,t,vals):
   if left==0:ans.add((a,b,c,t,vals));return
   for i in range(start,len(rows)):
    r=rows[i];q=(a+r[0],b+r[1],c+r[2],t+r[3])
    if all(q[j]<=target[j] for j in range(4)):rec(i,left-1,*q,vals+(r[2],))
  rec(0,size,0,0,0,0,());return tuple(ans)
 arrays=[astates(m,len(pts)) for m,pts in items];states={(0,0,0,0,())}
 for group_index,arr in enumerate(arrays):
  nxt=set()
  if group_index==len(arrays)-1:
   bysum=defaultdict(list)
   for x in arr:bysum[x[:4]].append(x[4])
   for a,b,c,t,sig in states:
    need=tuple(u-v for u,v in zip(target,(a,b,c,t)))
    for vals in bysum.get(need,[]):nxt.add((*target,sig+(vals,)))
  else:
   for a,b,c,t,sig in states:
    for x in arr:
     q=(a+x[0],b+x[1],c+x[2],t+x[3])
     if all(q[j]<=target[j] for j in range(4)):nxt.add((*q,sig+(x[4],)))
  states=nxt
 cases=[]
 for a,b,c,t,sig in states:
  if (a,b,c,t)!=target:continue
  d=[0]*n
  for (m,pts),vals in zip(items,sig):
   for p,v in zip(pts,vals):d[p]=v
  cases.append(tuple(d))
 cases=sorted(set(cases));meta={'n':n,'profile':prof,'H':H,'target':target,'slack':slack,'atoms':{str(k):v for k,v in items},'opts':{str(k):len(opts[k]) for k,_ in items},'atom_states':{str(k):len(arrays[i]) for i,(k,_) in enumerate(items)},'vectors':len(cases),'seconds':time.time()-st};return cases,meta
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--n',type=int,required=True);ap.add_argument('--profile',type=int,nargs=4,required=True);ap.add_argument('--rep',type=int,default=0);ap.add_argument('--allowed',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--meta',type=Path)
 a=ap.parse_args();p=tuple(a.profile);H=high(a.n,p[3],a.rep);A=[tuple(map(int,x.split())) for x in a.allowed.read_text().splitlines() if x.strip()];C,M=enumerate_cases(a.n,p,H,A);lines=['n\tb3\tb4\tb5\tb6\trep\t'+'\t'.join(f'd{i}' for i in range(a.n))]+['\t'.join(map(str,[a.n,*p,a.rep,*d])) for d in C];a.output.write_text('\n'.join(lines)+'\n');a.meta and a.meta.write_text(json.dumps(M,indent=2)+'\n');print(json.dumps(M))
if __name__=='__main__':main()
