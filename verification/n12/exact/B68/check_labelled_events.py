#!/usr/bin/env python3
from functools import lru_cache

def masks_from_moves(n, moves):
    p=list(range(n)); tris=[]; doubles=[]
    for l,z in moves:
        block=p[l:l+z]
        assert block==sorted(block), (p,l,z,block)
        m=sum(1<<x for x in block)
        (tris if z==3 else doubles).append(m)
        p[l:l+z]=reversed(block)
    assert p==list(reversed(range(n)))
    return tris,doubles

def check(n,tris):
    cov=[[0]*n for _ in range(n)]
    events=[]
    for m in tris:
        xs=[i for i in range(n) if m>>i&1]
        assert len(xs)==3
        events.append(m)
        for i,a in enumerate(xs):
            for b in xs[:i]:
                if cov[a][b]: return False,0
                cov[a][b]=1
    for a in range(n):
        for b in range(a):
            if not cov[a][b]: events.append((1<<a)|(1<<b))
    assert len(events)==n*(n-1)//2 - 2*len(tris)
    full=(1<<len(events))-1
    nodes=0
    @lru_cache(None)
    def dfs(p,rem):
        nonlocal nodes; nodes+=1
        if not rem:return p==tuple(reversed(range(n)))
        for j,m in enumerate(events):
            if not (rem>>j)&1:continue
            pos=[i for i,x in enumerate(p) if m>>x&1]
            if pos[-1]-pos[0]+1!=len(pos):continue
            l=pos[0]; block=p[l:l+len(pos)]
            if tuple(sorted(block))!=block:continue
            q=p[:l]+tuple(reversed(block))+p[l+len(pos):]
            if dfs(q,rem^(1<<j)):return True
        return False
    return dfs(tuple(range(n)),full),nodes

if __name__=='__main__':
    moves=[]
    for tok in '0:3 8:3 4:3 2:3 6:3 1:2 4:3 2:3 6:2 4:3 0:3 7:3 9:2 6:2 7:3 3:2 4:3 6:2 2:3 4:3 1:2 2:3 6:3'.split():
        l,z=map(int,tok.split(':'));moves.append((l,z))
    tr,db=masks_from_moves(11,moves)
    ok,nodes=check(11,tr)
    print('KNOWN_YES',ok,'triples',len(tr),'doubles',len(db),'nodes',nodes)
    assert ok
