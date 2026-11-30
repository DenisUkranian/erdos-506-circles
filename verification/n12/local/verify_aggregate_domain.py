import sys
sys.dont_write_bytecode=True
if not __debug__: raise SystemExit("Proof checks require Python assertions enabled")
"""Check that other omitted high-degree local rows do not create another gap.

Run with the extracted Erdos506_n12 path as argv[1]. This independent exact
audit uses existing proved forbidden local rows plus the separately replayed
impossibility of (12,1,5,1). It does not verify full block-packing terminals.
"""
from pathlib import Path
from math import comb
import sys, json

root=Path(sys.argv[1])
def table(name):
    return {tuple(map(int,line.split())) for line in (root/'local'/name).read_text().splitlines() if line.strip()}
allowed=table('n12_allowed96.tsv')|{(7,8,4,0)}
excluded=table('n12_impossible22.tsv')|{(8,9,0,2),(9,6,3,1),(10,3,6,0),(11,4,2,2),(12,1,5,1)}
rows=[]
for d6 in range(6):
    for d5 in range(10):
        for d4 in range(19):
            d3=55-10*d6-6*d5-3*d4
            r=(d3,d4,d5,d6)
            if d3<0 or d3-d5-2*d6<3 or 2*d3+3*d4+4*d5+5*d6<52: continue
            if d3-d5-2*d6==3 and r!=(7,8,4,0): continue
            if r not in excluded: rows.append(r)
assert len(rows)==129
assert allowed<=set(rows)
assert len(set(rows)-allowed)==32

def dp(rows,max4,max5,max6,maxmoment=None):
    # Bit k records an attainable sum of d4 equal to k.
    # Other indices record sum d5, sum d6, pair moment, and whether at least
    # one of the 32 additional high local rows was used.
    states={(0,0,0,False):1}
    mask=(1<<(max4+1))-1
    for _ in range(12):
        nxt={}
        for (a,b,m,flag),bits in states.items():
            for r in rows:
                aa,bb=a+r[2],b+r[3]
                mm=0 if maxmoment is None else m+comb(r[2]+r[3],2)
                if aa>max5 or bb>max6 or (maxmoment is not None and mm>maxmoment): continue
                v=(bits<<r[1])&mask
                if v:
                    key=(aa,bb,mm,flag or r not in allowed)
                    nxt[key]=nxt.get(key,0)|v
        states=nxt
    return states

all_states=dp(rows,164,60,12)
surviving=[]
for line in (root/'degree/profiles25.tsv').read_text().splitlines():
    if not line.strip() or line.startswith('#'): continue
    B,b3,b4,b5,b6=map(int,line.split())
    if all_states.get((5*b5,6*b6,0,True),0)&(1<<(4*b4)):
        surviving.append((B,b3,b4,b5,b6))
assert surviving==[(69,36,26,6,1)],surviving

# This sole aggregate survivor has only one 6-block, so d6<=1. Seven high
# blocks meet pairwise in at most two points: pair moment <=2*C(7,2)=42.
restricted=[r for r in rows if r[3]<=1 and r[2]<=6]
pair_states=dp(restricted,104,30,6,42)
assert not any(pair_states.get((30,6,m,True),0)&(1<<104) for m in range(43))
print(json.dumps({'arithmetic_local_rows':129,'additional_high_rows':32,
 'aggregate_survivor_profiles':surviving,'survivors_after_pair_moment':0,
 'status':'PASS','scope':'Other omitted high local rows are excluded by exact aggregate identities and pair moment; this does not close the 33,367 additional branches caused by the genuinely omitted (7,8,4,0).'},indent=2))
