#!/usr/bin/env python3
"""Independent complete census of three 5-subsets on eleven points.

Let a,b,c be their three pair intersections and t their triple intersection.
Pair intersections of distinct carriers are at most two. Their eight Venn
region sizes are therefore uniquely determined by (a,b,c,t). Enumerating
0<=a,b,c<=2 and 0<=t<=min(a,b,c), then requiring every region nonnegative,
is an exhaustive census, before applying any local-inversion pruning.
"""
from collections import Counter
from itertools import permutations,product
from pathlib import Path
import argparse,hashlib,json,re,sys

if sys.flags.optimize:
    raise SystemExit("Run without Python -O/-OO or PYTHONOPTIMIZE; exhaustive checks use assertions.")

ap=argparse.ArgumentParser();ap.add_argument('package',type=Path)
ap.add_argument('--terminal-log',type=Path);ap.add_argument('--json',type=Path,required=True)
args=ap.parse_args()
def canonical(row):
    return min(tuple(sorted(sum(1<<p[j] for j in range(3) if mask>>j&1) for mask in row))
               for p in permutations(range(3)))
def validate(row):
    assert len(row)==11 and all(0<=m<8 for m in row)
    blocks=[{p for p,m in enumerate(row) if m>>j&1} for j in range(3)]
    assert all(len(s)==5 for s in blocks)
    assert all(len(blocks[i]&blocks[j])<=2 for i in range(3) for j in range(i))
    return blocks

labelled=set();parameters={}
for a,b,c in product(range(3),repeat=3):
    for t in range(min(a,b,c)+1):
        counts={0:a+b+c-t-4,1:5-a-b+t,2:5-a-c+t,4:5-b-c+t,
                3:a-t,5:b-t,6:c-t,7:t}
        if min(counts.values())<0:continue
        row=tuple(m for m in range(8) for _ in range(counts[m]))
        validate(row);labelled.add(row)
        key=canonical(row);parameters.setdefault(key,[]).append({'a':a,'b':b,'c':c,'t':t})
generated=set(parameters)
path=args.package/'M3_dual_orbits.txt';retained={}
for line in path.read_text().splitlines():
    values=list(map(int,line.split()));assert len(values)==17
    oi,m,b4,*tail=values;row=tuple(values[6:]);assert m==3 and b4==28 and oi not in retained
    validate(row)
    key=canonical(row);assert key not in [v['canonical'] for v in retained.values()]
    retained[oi]={'canonical':key,'row':row}
assert set(retained)==set(range(7))
assert {v['canonical'] for v in retained.values()}==generated
assert len(generated)==7
terminal_text=args.terminal_log.read_text() if args.terminal_log else None
report={'status':'PASSED','scope':'census_and_terminal_links' if args.terminal_log else 'census_only',
        'census_status':'PASSED','terminal_coverage_status':'PASSED' if args.terminal_log else 'NOT_REQUESTED',
        'labelled_block_systems_up_to_point_relabelling':len(labelled),
        'support_orbits':len(generated),'retained_file_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
        'census_method':'Complete eight-region Venn enumeration, then all six permutations of the three block labels',
        'orbits':[],'fresh_terminal_log_checked':bool(args.terminal_log)}
for oi,v in sorted(retained.items()):
    hist=Counter(m.bit_count() for m in v['row'])
    capsum=sum(13-2*m.bit_count() for m in v['row'])
    assert capsum-4*28==1
    if oi==3:
        assert Counter(v['row'])==Counter({1:3,2:3,4:3,7:2})
        terminal=['verify_n11_B54_M3_orbit3_private_deficit.cpp 3 0',
                  'verify_n11_B54_M3_orbit3_common_deficit.py']
        if terminal_text:
            assert re.search(r'^orbit=3 slack=1 result=UNSAT .*targets=1 .*leaves=0 ',terminal_text,re.M)
            assert 'surviving residual 15-block completions = 0' in terminal_text
            assert 'n=11 B=54 M3 orbit3 common-deficit terminal: PASSED' in terminal_text
    else:
        terminal=[f'verify_n11_B54_M3_complete_terminal.cpp {oi}']
        if terminal_text:
            assert re.search(rf'^orbit={oi} slack=1 result=UNSAT .*targets=11 .*leaves=0 ',terminal_text,re.M)
    report['orbits'].append({'id':oi,'canonical_masks':list(v['canonical']),
                            'venn_parameters':parameters[v['canonical']],
                            'degree_histogram':dict(sorted(hist.items())),'four_block_degree_slack':1,
                            'terminal_commands':terminal})
if args.terminal_log:report['fresh_terminal_log_sha256']=hashlib.sha256(args.terminal_log.read_bytes()).hexdigest()
args.json.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
print('N11_M3_COMPLETE_SUPPORT_CENSUS=PASSED orbits=7')
if args.terminal_log:
    print('N11_M3_TERMINAL_LINKS=PASSED orbits=7')
else:
    print('N11_M3_TERMINAL_LINKS=NOT_REQUESTED')
