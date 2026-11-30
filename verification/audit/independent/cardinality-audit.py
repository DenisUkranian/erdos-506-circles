from pathlib import Path
import importlib.util,itertools,time
p=next(Path('nested/base').iterdir())/'n=10/01_COMPLETE_WORKING_PACKAGE/generate_erdos506_n10_max5_circle_cnf.py'
spec=importlib.util.spec_from_file_location('generator',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def sat(clauses):
 while True:
  if not clauses:return True
  if any(not c for c in clauses):return False
  units=[c[0] for c in clauses if len(c)==1]
  if not units:break
  a=units[0]
  clauses=[tuple(v for v in c if v!=-a) for c in clauses if a not in c]
 a=min(clauses,key=len)[0]
 return sat(clauses+[(a,)]) or sat(clauses+[(-a,)])
cases=0
for kind in ['at_most','at_least']:
 for n in range(9):
  for bound in range(-1,n+2):
   c=m.CNF();xs=[c.var('x'+str(i)) for i in range(n)]
   getattr(c,kind)(xs,bound)
   for bits in itertools.product([False,True],repeat=n):
    cs=c.clauses+[(v if b else -v,) for v,b in zip(xs,bits)]
    expect=(sum(bits)<=bound if kind=='at_most' else sum(bits)>=bound)
    got=sat(cs)
    assert got==expect,(kind,n,bound,bits,got,expect)
    cases+=1
print('INDEPENDENT_CARDINALITY_ENCODING_EXHAUSTIVE=PASSED assignments',cases,'n=0..8 bounds=-1..n+1')
