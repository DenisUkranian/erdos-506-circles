#!/usr/bin/env python3
"""Independent finite arithmetic and graph census behind the canonical split."""
import argparse, ast, hashlib, importlib.util, itertools, json, sys
from pathlib import Path

if sys.flags.optimize:
    raise SystemExit('Run without Python optimization; this checker uses assertions.')
ap=argparse.ArgumentParser();ap.add_argument('--package',type=Path,required=True)
ap.add_argument('--json',type=Path,required=True);args=ap.parse_args()
pins={'verify_erdos506_n10_max5_circle_AA_exact.py':'1fa2e528a88e65088118ff9a1e171ddd1543e55bf431c2ab797313bc4ee59604',
      'verify_erdos506_n10_max5_circle_AB_exact.py':'7ef4a631a11a1bcab406c56919456ba2290cf6d4e18ad2b57bcd2436a9714c43'}
constants={}
schedules={}
for name,pin in pins.items():
    p=args.package/name;assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
    tree=ast.parse(p.read_text());constants[name]={}
    for node in tree.body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
            key=node.targets[0].id
            if key in {'LINE_CASES','TYPE_COUNTS','UNUSED_AA_ORBITS'}:
                constants[name][key]=ast.literal_eval(node.value)
    spec=importlib.util.spec_from_file_location('schedule_'+name,p)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    schedules[name]=module.exhaustive_cases()
aa=constants[next(iter(pins))];ab=constants[list(pins)[1]]
intervals={}
for k in range(1,7):
    values=[]
    for h in range(31):
        t=120-10*k-4*h
        if t>=0 and 3*t>=40 and k+h+t<=47:values.append(h)
    assert values==list(range(25-3*k,(106-10*k)//4+1))
    intervals[k]=values
line_cases=tuple((l4,L) for l4 in range(16) for L in range(13,16) if L+l4<=15)
assert line_cases==aa['LINE_CASES']==ab['LINE_CASES']
types=tuple((a,b,c) for a in range(10) for b in range(14) for c in range(14)
            if a+b+c==13 and 2*(a+b)<=25 and b+3*c<=10)
assert types==aa['TYPE_COUNTS']==ab['TYPE_COUNTS']
points=range(5);edges=tuple(itertools.combinations(points,2));perms=tuple(itertools.permutations(points))
def canonical(es):
    return min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in es)) for p in perms)
orbit_counts={}
for line_type,reps in aa['UNUSED_AA_ORBITS'].items():
    edge_count=10-line_type[0]
    all_orbits={canonical(es) for es in itertools.combinations(edges,edge_count)}
    normalized=[tuple(tuple(map(int,edge)) for edge in rep) for rep in reps]
    assert all((0,1) in es for es in normalized)
    stored={canonical(es) for es in normalized}
    assert len(stored)==len(reps) and stored==all_orbits
    orbit_counts[edge_count]=len(stored)
triples=tuple(map(set,itertools.combinations(points,3)))
three_bbb=[ts for ts in itertools.combinations(triples,3)
           if all(len(x&y)<=1 for x,y in itertools.combinations(ts,2))]
assert not three_bbb

# Independently verify that every arithmetic parent cell is actually present
# as an unrestricted case or replaced by exactly the advertised complete split.
def parse_options(argv):
    parsed={};current=None
    for token in argv:
        if token.startswith('--'):
            assert token not in parsed
            current=token;parsed[current]=[]
        else:
            assert current is not None
            parsed[current].append(token)
    return {key:tuple(value) for key,value in parsed.items()}
schedule_sizes={}
for name,cases in schedules.items():
    assert len(cases)==len({case for case,_ in cases})==61
    parsed={case:parse_options(argv) for case,argv in cases};covered=set()
    for k in range(1,5):
        for h in intervals[k]:
            group={case:d for case,d in parsed.items()
                   if d.get('--num-five-circles')==(str(k),) and d.get('--num-four-blocks')==(str(h),)}
            assert group
            base={'--num-five-circles','--num-four-blocks'}
            if h!=min(intervals[k]):
                assert len(group)==1 and set(next(iter(group.values())))==base
                covered.update(group);continue
            for l4,L in line_cases:
                cell={case:d for case,d in group.items()
                      if d.get('--num-four-lines')==(str(l4),) and d.get('--num-lines')==(str(L),)}
                assert cell
                required=base|{'--num-four-lines','--num-lines'}
                if all('--line-type-counts' not in d for d in cell.values()):
                    assert len(cell)==1 and set(next(iter(cell.values())))==required
                else:
                    assert (l4,L)==(0,13)
                    for line_type in types:
                        members=[d for d in cell.values() if d.get('--line-type-counts')==tuple(map(str,line_type))]
                        assert members
                        if any('--unused-aa-edges' in d for d in members):
                            assert '_AA_' in name and line_type in aa['UNUSED_AA_ORBITS']
                            assert all(set(d)==required|{'--line-type-counts','--unused-aa-edges'} for d in members)
                            assert {d['--unused-aa-edges'] for d in members}==set(aa['UNUSED_AA_ORBITS'][line_type])
                            assert len(members)==len(aa['UNUSED_AA_ORBITS'][line_type])
                        else:
                            assert len(members)==1 and set(members[0])==required|{'--line-type-counts'}
                    assert all(tuple(map(int,d['--line-type-counts'])) in types for d in cell.values())
                covered.update(cell)
            assert set(group)<=covered
    for flag,k in [('--num-five-circles',5),('--num-five-circles',6),('--min-five-circles',7)]:
        group={case:d for case,d in parsed.items() if d.get(flag)==(str(k),)}
        assert len(group)==1 and next(iter(group.values()))=={flag:(str(k),)}
        covered.update(group)
    assert covered==set(parsed)
    schedule_sizes[name]=len(cases)
report={'status':'PASSED','scope':'Finite arithmetic and graph-isomorphism coverage, not SAT solving',
        'canonical_driver_sha256':pins,'four_block_intervals':intervals,'tight_line_cases':line_cases,
        'line_type_rows':types,'unused_AA_graph_orbits':orbit_counts,
        'exact_driver_schedule_coverage':schedule_sizes,
        'three_pair_disjoint_BBB_lines_on_five_points':0,
        'geometric_dependency':'The accompanying note proves why a=10 is impossible in the AB branch and why ordinary-pair renormalization is valid.'}
args.json.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2));print('N10_CANONICAL_CASE_COVERAGE=PASSED')
