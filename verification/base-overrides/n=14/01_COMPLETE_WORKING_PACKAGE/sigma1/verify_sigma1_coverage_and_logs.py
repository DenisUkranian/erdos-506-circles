#!/usr/bin/env python3
import sys
print('NONCERTIFYING_N14_LEGACY: the 86 sigma-one NO logs use an inconsistent crossing budget; use the formal replacement.', file=sys.stderr)
raise SystemExit(64)
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
Ts=[(6,20,2,0,0),(9,13,5,0,0),(12,6,8,0,0),(8,16,2,1,0),(11,9,5,1,0),(14,2,8,1,0),(10,12,2,2,0),(13,5,5,2,0),(12,8,2,3,0),(9,14,2,0,1),(12,7,5,0,1),(11,10,2,1,1)]

def residual(t,a):
    # delete a root line: a_k = number of k-fold vertices on that line
    return tuple(t[i]-a[i]+(a[i+1] if i<4 else 0) for i in range(5))

def deletion_ok(t,a):
    r=residual(t,a)
    t2,t3,t4,t5,t6=r
    if min(r)<0:return False
    # Melchior on 12-line residual
    if t2 < 3+t4+2*t5+3*t6:return False
    # internally verified real/pseudoline orchard cap T3(12)<=19
    if t3>19:return False
    # Shnurnikov for 12 pseudolines (max multiplicity here <=6 <= n-3)
    if 2*t2+3*t3 < 16+t4+5*t5+9*t6:return False
    return True

def hitting_jobs():
    out=[]
    for ti,t in enumerate(Ts):
        m=max(i+2 for i,x in enumerate(t) if x) # maximal point multiplicity
        mi=m-2
        for a6 in range(t[4]+1):
         for a5 in range(t[3]+1):
          for a4 in range(t[2]+1):
           for a3 in range(t[1]+1):
            a2=12-2*a3-3*a4-4*a5-5*a6
            if not(0<=a2<=t[0]):continue
            a=(a2,a3,a4,a5,a6)
            if a[mi]<1:continue # line through a max-multiplicity vertex
            if deletion_ok(t,a):out.append((ti,t,a))
    return out
jobs=hitting_jobs()
assert len(jobs)==86, len(jobs)
counts=Counter(ti for ti,_,_ in jobs)
assert [counts[i] for i in range(12)]==[3,8,8,7,7,4,10,10,11,5,5,8]
# Compare to frozen job list.
frozen=[]
for line in (HERE/'sigma1_jobs.txt').read_text().splitlines():
    ti,ts,aa=line.split('|'); frozen.append((int(ti),tuple(map(int,ts.split())),tuple(map(int,aa.split()))))
assert set(frozen)==set(jobs) and len(frozen)==86
# Audit saved exhaustive outputs.
logs=[]; total_nodes=0
for p in sorted((HERE/'logs').glob('*.txt')):
    s=p.read_text().strip(); parts=s.split('|')
    assert len(parts)>=6,(p,s)
    assert parts[4]=='NO',(p,s)
    assert 'timed=0' in parts[5],(p,s)
    n=int(parts[5].split('nodes=')[1].split()[0]); total_nodes+=n
    logs.append(p)
assert len(logs)==86,len(logs)
print('defect-1 t-vectors=',len(Ts))
print('complete max-multiplicity-line hitting set=',len(jobs),'by vector=',[counts[i] for i in range(12)])
print('saved exhaustive NO logs=',len(logs),'total nodes=',total_nodes)
print('Therefore local Melchior defect sigma=1 is impossible: PASSED')
