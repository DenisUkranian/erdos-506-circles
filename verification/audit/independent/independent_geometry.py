#!/usr/bin/env python3
"""Independent exact geometry checks, written for the 2026-11-30 audit.

No imports from either Erdős 506 project. Arithmetic is in Q(sqrt(7));
the rational example is the subfield with second coordinate zero.
"""
from fractions import Fraction as F
from dataclasses import dataclass
from itertools import combinations
from collections import Counter
from pathlib import Path
import json

@dataclass(frozen=True)
class K:
    a: F = F(0)
    b: F = F(0)
    def __post_init__(self):
        object.__setattr__(self,'a',F(self.a))
        object.__setattr__(self,'b',F(self.b))
    @staticmethod
    def coerce(x): return x if isinstance(x,K) else K(x)
    def __add__(self,y):
        y=K.coerce(y); return K(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self): return K(-self.a,-self.b)
    def __sub__(self,y): return self+-K.coerce(y)
    def __rsub__(self,y): return K.coerce(y)+-self
    def __mul__(self,y):
        y=K.coerce(y); return K(self.a*y.a+7*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=K.coerce(y); d=y.a*y.a-7*y.b*y.b
        if not d: raise ZeroDivisionError
        return self*K(y.a/d,-y.b/d)
    def __bool__(self): return bool(self.a or self.b)
    def __str__(self): return str(self.a) if not self.b else f'({self.a})+({self.b})*sqrt(7)'

def line(p,q):
    x,y=p; X,Y=q
    c=(y-Y,X-x,x*Y-X*y)
    v=next(a for a in c if a)
    return tuple(a/v for a in c)

def circle(p,q,r):
    x,y=p; X,Y=q; u,v=r
    a,b,c,d=X-x,Y-y,u-x,v-y
    det=a*d-b*c
    if not det: return None
    e=-(X*X+Y*Y-x*x-y*y)
    f=-(u*u+v*v-x*x-y*y)
    A=(e*d-b*f)/det; B=(a*f-e*c)/det
    return A,B,-(x*x+y*y+A*x+B*y)

def circles_and_rich_lines(points):
    circs={}; lines={}
    for i,j,k in combinations(range(len(points)),3):
        c=circle(points[i],points[j],points[k])
        if c is None:
            ell=line(points[i],points[j])
            lines.setdefault(ell,set()).update((i,j,k))
        else: circs.setdefault(c,set()).update((i,j,k))
    return circs,lines

def all_line_profile(points):
    lines={}
    for i,j in combinations(range(len(points)),2):
        lines.setdefault(line(points[i],points[j]),set()).update((i,j))
    return dict(sorted(Counter(map(len,lines.values())).items()))

def main():
    U=K(0,1)
    P=[(K(F(-3,2)),U/2),(K(F(-1,2)),U/2),(K(F(1,2)),U/2),(K(F(3,2)),U/2),
       ((1-U)/4,(1+U)/4),(-(1+U)/4,(U-1)/4),((U-1)/4,(U+1)/4),((U+1)/4,(U-1)/4)]
    cs,ls=circles_and_rich_lines(P)
    labels=lambda values:sorted(''.join(chr(65+i) for i in sorted(v)) for v in values)
    assert len(cs)==17 and Counter(map(len,cs.values()))=={3:6,4:11}
    assert labels(ls.values())==['ABCD','AEH','DFG']
    q11_projective=[(0,0,1),(0,1,1),(0,2,1),(1,0,1),(1,1,1),(1,2,1),(2,1,1),
                    (1,0,0),(0,1,0),(1,1,0),(1,-1,0)]
    Q=[(K(F(x,x+3*y+11*z)),K(F(y,x+3*y+11*z))) for x,y,z in q11_projective]
    assert len(set(Q))==11
    profile=all_line_profile(Q)
    assert profile=={2:7,3:8,4:4},profile
    center=(K(17),K(19))
    S=[center]
    for x,y in Q:
        dx,dy=x-center[0],y-center[1]; norm=dx*dx+dy*dy
        S.append((center[0]+dx/norm,center[1]+dy/norm))
    sc,sl=circles_and_rich_lines(S)
    root=Counter(len(v) for v in list(sc.values())+list(sl.values()) if 0 in v)
    assert dict(root)=={3:7,4:8,5:4},root
    assert max(map(len,list(sc.values())+list(sl.values())))<12
    row=(7,8,4,0)
    d3,d4,d5,d6=row
    tau=d3-d5-2*d6-3+2*d3+3*d4+4*d5+5*d6-52-3
    assert tau==-1
    standard=[]
    for n in [4,5,9,12,13,16]:
        points=[(K(0),K(0))]
        for t in range(1,(n-1)//2+1):
            v=(K(F(1-t*t,1+t*t)),K(F(2*t,1+t*t)))
            points += [v,(-v[0],-v[1])]
        if (n-1)%2: points.append((K(1),K(0)))
        assert len(set(points))==n
        circles,_=circles_and_rich_lines(points)
        expected=1+(n-1)*(n-2)//2-(n-1)//2
        assert len(circles)==expected
        standard.append({'n':n,'exact_circle_count':len(circles)})
    data={
      'n8':{'circles':len(cs),'circle_blocks':labels(cs.values()),'rich_line_blocks':labels(ls.values())},
      'n12_omitted_local_type':{
        'Q11_projective':q11_projective,'affine_chart':'(x,y,z) -> (x/(x+3y+11z),y/(x+3y+11z))',
        'Q11_line_profile':profile,'inversion_center':[17,19],
        'S12_coordinates':[[str(x),str(y)] for x,y in S],
        'root_generalized_block_degrees':list(row),'package_tau':tau,
        'S12_total_circles':len(sc),'S12_rich_lines':len(sl),
        'S12_max_block':max(map(len,list(sc.values())+list(sl.values()))),
        'scope':'This is a real local admissibility witness, not a counterexample to f(12)=51 or to a conditional global exclusion under q<=50.'},
      'standard_construction':standard,
      'result':'PASS'
    }
    dest=Path(__file__).with_name('independent_geometry_results.json')
    dest.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data,indent=2))

if __name__=='__main__':main()
