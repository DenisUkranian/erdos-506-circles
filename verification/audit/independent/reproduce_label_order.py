#!/usr/bin/env python3
"""Reproduce the label-order false negative in the n12 B68 r2 checker.

The original source is compiled unchanged into a harness. Separately, Python
constructs and checks a full allowable-sequence witness for the relabelled star.
This disproves the claimed combinatorial rejection, not the extremal theorem.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from tempfile import TemporaryDirectory
import subprocess, json, hashlib

HERE=Path(__file__).resolve().parent
SOURCE=HERE/'original_verify_n12_B68_r2_root.cpp'
TRI=[7,1792,112,73,1168,1057,1034,162,1092,529,274,552,644,292,448,28]
PERM=[2,0,6,3,7,8,10,4,5,1,9]
N=11

def vertices(mask):return tuple(i for i in range(N) if mask>>i&1)
def image(mask):return sum(1<<PERM[i] for i in vertices(mask))

def trace_for(tri):
    covered=[tuple(sorted(p)) for m in tri for p in combinations(vertices(m),2)]
    assert len(set(covered))==48
    missing=[p for p in combinations(range(N),2) if p not in set(covered)]
    events=tri+[sum(1<<i for i in p) for p in missing]
    @lru_cache(None)
    def dfs(order,remaining):
        if not remaining:return () if order==tuple(reversed(range(N))) else None
        for e,m in enumerate(events):
            if not (remaining>>e&1):continue
            places=[i for i,x in enumerate(order) if m>>x&1]
            lo,hi=min(places),max(places)
            if hi-lo+1 != len(places):continue
            window=order[lo:hi+1]
            if tuple(sorted(window)) != window:continue
            nxt=order[:lo]+tuple(reversed(window))+order[hi+1:]
            result=dfs(nxt,remaining^(1<<e))
            if result is not None:return (e,)+result
        return None
    result=dfs(tuple(range(N)),(1<<len(events))-1)
    assert result is not None
    return [events[e] for e in result]

def validate(order,events):
    start=tuple(order);order=list(order);seen=set();steps=[]
    for mask in events:
        v=vertices(mask);pos=[order.index(x) for x in v]
        lo,hi=min(pos),max(pos)
        assert hi-lo+1==len(pos)
        crossing=set(combinations(sorted(v),2))
        assert not (crossing&seen)
        seen|=crossing
        order[lo:hi+1]=reversed(order[lo:hi+1])
        steps.append({'vertices':list(v),'position':lo,'order_after':order.copy()})
    assert tuple(order)==start[::-1]
    assert len(seen)==N*(N-1)//2
    return steps

def main():
    changed=list(map(image,TRI))
    H1=set(range(6));H2={0,1,6,7,8,9}
    assert len(changed)==16 and len(set(changed))==16
    assert all(len(set(vertices(m))&H1)<=2 and len(set(vertices(m))&H2)<=2 for m in changed)
    assert all((a&b).bit_count()<=1 for a,b in combinations(changed,2))
    original_trace=trace_for(TRI)
    mapped_trace=list(map(image,original_trace))
    steps=validate(PERM,mapped_trace)
    harness='#define main original_package_main\n#include '+json.dumps(str(SOURCE))+'\n#undef main\n'
    harness+='int main(){std::vector<uint16_t> a={'+','.join(map(str,TRI))+'};'
    harness+='std::vector<uint16_t>b={'+','.join(map(str,changed))+'};Allow x,y;'
    harness+='bool ax=x.run(a),by=y.run(b);std::cout<<ax<<" "<<by<<"\\n";return (ax&&!by)?0:7;}\n'
    with TemporaryDirectory(prefix='erdos506_label_audit_') as td:
        td=Path(td);src=td/'harness.cpp';exe=td/'test'
        src.write_text(harness)
        subprocess.run(['g++','-O2','-std=c++20',str(src),'-o',str(exe)],check=True)
        result=subprocess.run([str(exe)],capture_output=True,text=True,check=True)
    assert result.stdout.strip()=='1 0'
    data={'source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
          'original_selftest_masks':TRI,'old_to_new_labels':PERM,'relabelled_star_masks':changed,
          'satisfies_all_enumerated_star_constraints':True,
          'unmodified_checker_original':True,'unmodified_checker_relabelled':False,
          'independent_valid_allowable_witness':True,'initial_order':PERM,
          'event_masks':mapped_trace,'steps':steps,'each_pair_crossed_once':55,
          'scope':'False-negative combinatorial terminal; not a 12-point Euclidean counterexample with fewer than 51 circles.'}
    HERE.joinpath('label-order-results.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k not in ['steps','event_masks']},indent=2))

if __name__=='__main__':main()
