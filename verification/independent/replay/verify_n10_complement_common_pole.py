#!/usr/bin/env python3
"""Independently check the complementary n=10 common-pole terminals.

The supplied canonical source is authenticated before import. This regenerates
its q=20 designs and all nine maximal line families, then proves the metric
obstruction directly for all eight noncollision angular states of each family.
It does not run the q=19 search or the separate 122 SAT cases.

For radius ratio r>0, r!=1, a mixed support has a nonzero generalized-circle
coefficient row (A,B,C,D) over Q(zeta_10)[r]. A common finite pole would annihilate
all rows with the nonzero vector (z*conj(z),z,conj(z),1); a common pole at infinity
would make every A vanish. In either case every 4x4 minor must vanish.
Each case below has a finite set of minor witnesses with gcd r*(r*r-1)^3,
which cannot vanish in the admissible radius domain.
"""
from pathlib import Path
import argparse,hashlib,sys
import sympy
if sys.flags.optimize:
    raise SystemExit('Run without Python optimization; exhaustive assertions must remain enabled.')
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--source',type=Path,required=True,help='Canonical verify_erdos506_n10_complement55_exact.py')
ap.add_argument('--json',type=Path,required=True,help='New result path; must not exist')
args=ap.parse_args()
if args.json.exists():
    ap.error('--json must not already exist')
source=args.source.resolve()
SOURCE_SHA256='efb2657254639f8ebb6a0f88076aaa6149e5fcef64c0b7fb33f0ed2a9599b96f'
if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA256:
    ap.error('Canonical source SHA-256 mismatch')
args.json.parent.mkdir(parents=True,exist_ok=True)
import importlib.util,itertools,json,time
from sympy import QQ, Poly, Symbol, exp, I, pi
from sympy.polys.rings import ring
spec=importlib.util.spec_from_file_location('complement',source);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
start=time.monotonic();solutions=m.enumerate_q20_designs();reps,sizes=m.q20_orbit_representatives(solutions);m.verify_angular_certificates(reps)
regular=reps[4];cross_ids=[10*a+b for a,b in m.mask_pairs(regular)];covered=set()
for cid in cross_ids:covered.update(m.COVER[cid])
uids=tuple(cross_ids+[100+i for i in range(100) if i not in covered]);assert m.clique_number(uids)==10
cliques=m.all_maximum_cliques(uids,10)
line_sets=sorted({tuple(sorted(tuple(sorted(m.UNIVERSE[uids[v]])) for v in c)) for c in cliques})
assert len(line_sets)==9
print('ENUMERATION',len(solutions),sizes,'line sets',len(line_sets),'seconds',time.monotonic()-start,flush=True)
K=QQ.algebraic_field(exp(I*pi/5));R,r=ring('r',K);z=R.ground_new(K.unit);powers=[z**i for i in range(10)]
perms=list(itertools.permutations(range(4)))
signs=[(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4)) for p in perms]
def det4(rows):
 out=R.zero
 for p,sign in zip(perms,signs):
  v=R.one
  for i in range(4):v*=rows[i][p[i]]
  out+=sign*v
 return out

def circle_row(support,angles):
 a=[x for x in support if x<5];b=[x for x in support if x>=5]
 assert (len(a),len(b)) in ((1,2),(2,1),(2,2))
 if len(a)==2:pair=a;singleton=b[0];q,h=r,R.one
 else:pair=b;singleton=a[0];q,h=R.one,r
 u,v=[angles[x] for x in pair];w=angles[singleton]
 L=powers[u]+powers[v];P=powers[(u+v)%10];s=powers[w]+P*powers[(-w)%10]
 row=[q*L-h*s,h*h-q*q,P*(h*h-q*q),q*h*(q*s-h*L)]
 for point in support:
  radius=r if point<5 else R.one;phase=powers[angles[point]];conj=powers[(-angles[point])%10]
  assert row[0]*radius**2+row[1]*radius*phase+row[2]*radius*conj+row[3]==0
 return row

def strip_obvious(g):
 factors=[]
 for name,f in [('r',r),('r-1',r-1),('r+1',r+1)]:
  while g and g.rem(f)==0:g=g.exquo(f);factors.append(name)
 return g,factors
report={'source_sha256':SOURCE_SHA256,'sympy_version':sympy.__version__,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'command':sys.argv,'q20_normalized':len(solutions),'q20_orbits':len(reps),'line_sets':line_sets,'cases':[],'scope':'Exact common-pole matrix obstruction for the regular complementary 5+5 branch. All 4-minors are polynomial identities in the positive radius ratio over Q(zeta_10).'}
for family_id,family in enumerate(line_sets):
 for k in range(1,5):
  for epsilon in range(2):
   angles=tuple((k*phase+(5 if epsilon and point>=5 else 0))%10 for point,phase in enumerate(m.REGULAR_RESIDUES))
   assert len(set(angles[:5]))==len(set(angles[5:]))==5
   rows=[circle_row(s,angles) for s in family]
   g=R.zero;witnesses=[];remaining=None
   for subset in itertools.combinations(range(10),4):
    determinant=det4([rows[x] for x in subset])
    if not determinant:continue
    ng=determinant.monic() if not g else g.gcd(determinant).monic()
    if ng!=g:witnesses.append({'rows':subset,'determinant':str(determinant.as_expr())})
    g=ng;remaining,factors=strip_obvious(g)
    if remaining.degree()==0:break
   row={'family':family_id,'torsion_k':k,'relative_half_turn':epsilon,'gcd':str(g.as_expr()),'obvious_factors':factors,'remaining':str(remaining.as_expr()),'remaining_degree':remaining.degree(),'determinant_witnesses':witnesses,'proved_no_common_pole':remaining.degree()==0}
   report['cases'].append(row)
   print('CASE',family_id,k,epsilon,'residual degree',row['remaining_degree'],'gcd',row['gcd'],flush=True)
   args.json.write_text(json.dumps(report,indent=2)+'\n')
report['passed']=all(row['proved_no_common_pole'] for row in report['cases']);report['elapsed_seconds']=time.monotonic()-start
args.json.write_text(json.dumps(report,indent=2)+'\n')
if not report['passed'] or len(report['cases'])!=72:
    raise SystemExit('N10_COMMON_POLE_METRIC=FAILED')
print('N10_COMMON_POLE_METRIC=PASSED cases=72',flush=True)
