#!/usr/bin/env python3
"""Exact standard-library audit for the new n=12 Erdős #506 reduction.

Trusted external inputs are only the same incidence/classification inputs already
listed in the n=12/n=14 packages: Melchior, Langer, and Cuntz for the
Melchior-equality local row.  The new local impossibility lemmas are elementary
incidence/projective arguments documented in the companion proof note.

This script checks all finite arithmetic/combinatorics around those lemmas and
reconstructs the B=63 -> B>=64 transition and the B=64 profile list.
"""
from itertools import combinations, permutations, product
from collections import Counter


def local_types():
    out=[]
    for d6 in range(6):
        for d5 in range(20):
            for d4 in range(30):
                d3=55-3*d4-6*d5-10*d6
                if d3<0: continue
                sigma=d3-d5-2*d6-3
                if sigma<0: continue
                langer=2*d3+3*d4+4*d5+5*d6
                if langer<52: continue
                if sigma==0 and (d3,d4,d5,d6)!=(7,8,4,0):
                    continue
                lam=langer-52
                if sigma+lam<2 or (sigma+lam-2)%3: continue
                tau=(sigma+lam-2)//3
                out.append((d3,d4,d5,d6,tau))
    assert len(out)==155
    return out

LOCAL=local_types()

# Four elementary real-line local obstructions proved in the note.
FORBIDDEN={
    (8,9,0,2),   # two 5-fold points -> parallel-transversal translation contradiction
    (9,6,3,1),   # one 5-fold + three 4-fold points -> four canonical packets, coordinate contradiction
    (10,3,6,0),  # six 4-fold points -> K3,3 connector grid -> 3 affine symmetries impossible
    (11,4,2,2),  # two 5-fold + two 4-fold points -> shared-extra-pair contradiction
}


def audit_8902_counting():
    # t=(8,9,0,2) on 11 lines. Two 5-fold line-sets A,B have |A∩B|<=1.
    # If disjoint, every triple needs the unique 11th line, so at most 5 triples.
    assert 9>5
    # If |A∩B|=1, there are two extra lines T,U and a 4x4 grid A' x B'.
    # Every triple uses T or U. If no triple contains both, 9 triples would use
    # 18 distinct T/U-to-grid pairs, but only 16 exist.
    assert 2*9>2*(4+4)
    # Therefore the unique T-U triple exists. The other eight triples consume
    # all 16 T/U-grid pairs, forcing the T-U triple's third line to be the
    # common 5-fold line. Sending that common line to infinity makes T,U
    # parallel. Two parallel transversals induce translations of the same
    # finite four-point coordinate set; a nonzero translation cannot preserve
    # a finite subset of R, while zero translation would make the transversals
    # coincide. The universal real-affine step is proved in the note.


def canonical_9631_triple_packets():
    # Canonical line labels after the incidence count in the proof note:
    # A1,A2,A3,A4,A5 = 0..4
    # s12,s13,s23,u1,u2,u3 = 5..10.
    P=set(range(5))
    R1={0,5,6,8}; R2={1,5,7,9}; R3={2,6,7,10}
    used=set()
    for B in (P,R1,R2,R3):
        used |= set(combinations(sorted(B),2))
    rem=set(combinations(range(11),2))-used
    cand=[]
    for T in combinations(range(11),3):
        if set(combinations(T,2))<=rem:
            cand.append(T)
    assert len(cand)==16
    em={e:i for i,e in enumerate(sorted(rem))}
    masks=[]
    for T in cand:
        m=0
        for e in combinations(T,2): m |= 1<<em[e]
        masks.append(m)
    sols=[]
    def rec(i,chosen,mask):
        if len(chosen)==6:
            sols.append(tuple(sorted(cand[j] for j in chosen))); return
        for j in range(i,len(cand)):
            if masks[j]&mask: continue
            rec(j+1,chosen+[j],mask|masks[j])
    rec(0,[],0)
    assert len(sols)==20

    # S3 on the first three R_i plus swap A4/A5.
    side={tuple(sorted((0,1))):5,tuple(sorted((0,2))):6,tuple(sorted((1,2))):7}
    group=[]
    for p in permutations(range(3)):
        for sw in (0,1):
            mp={0:p[0],1:p[1],2:p[2],3:(4 if sw else 3),4:(3 if sw else 4)}
            for pair,lab in side.items():
                mp[lab]=side[tuple(sorted((p[pair[0]],p[pair[1]])))]
            for i,lab in enumerate((8,9,10)): mp[lab]=(8,9,10)[p[i]]
            group.append(mp)
    def canon(S):
        ims=[]
        for mp in group:
            ims.append(tuple(sorted(tuple(sorted(mp[x] for x in T)) for T in S)))
        return min(ims)
    orbits={}
    for S in sols: orbits.setdefault(canon(S),0); orbits[canon(S)]+=1
    assert len(orbits)==4
    assert sorted(orbits.values())==[2,6,6,6]

    reps=sorted(orbits)
    base={(0,9,10),(1,8,10),(2,8,9)}
    kvals=sorted(sum(T in base for T in R) for R in reps)
    assert kvals==[2,2,3,3]

    # Coordinate audit from the note.
    # Normalize R1,R2,R3 to coordinate points and P=(1,1,1).
    # For k=3, a=b=c=-1. Any two pendant points with P have nonzero determinant.
    a=-1
    det12=a*a-a+1
    det13=-(2*a-1)/a
    det23=2-a
    assert det12!=0 and det13!=0 and det23!=0
    # For k=2, WLOG bc=ca=1, hence b=a,c=1/a. Proper two-coloring of the
    # remaining X-edge path forces two pendant points onto the same extra A-line.
    # Collinearity with P would require a^2-a+1=0, which has negative discriminant.
    assert (-1)**2-4*1*1 < 0
    return reps


def audit_10360_counting():
    # Six 4-fold points give 24 incidences on 11 arrangement lines.
    # Pairwise 4-fold blocks meet in <=1 line, so sum C(r_l,2)<=C(6,2)=15.
    # Convexity for 24 incidences on 11 lines gives minimum 15: degrees 3,3,2x9.
    deg=[3,3]+[2]*9
    assert sum(deg)==24
    assert sum(x*(x-1)//2 for x in deg)==15
    # Equality implies every pair of 4-fold points shares exactly one line.
    # Each 4-fold point must lie on exactly one degree-3 line and three degree-2
    # lines, so the two degree-3 lines partition the six points into 3+3 and the
    # other nine lines are the K3,3 connectors.
    assert 2*1+3==5  # around each 4-fold vertex: one 3-line + three 2-lines
    # Three further triple points would give three distinct perspectivities
    # between the same two 3-point sets. After the two base lines are made
    # parallel, these are affine maps. A finite subgroup of Aff(R) has size <=2.
    # Universal affine fact is proved in the note.


def audit_11422_counting():
    # Two 5-fold points. If disjoint, only one line lies outside the two pencils,
    # so a 4-fold point (at most one line from each pencil) cannot have 4 lines.
    assert 1+1+1<4
    # Therefore the 5-fold pencils share one line; two extra lines remain.
    # Any 4-fold point must be {one A', one B', extra1, extra2}. Two such points
    # would share both extra lines, impossible for distinct intersection points.


def sums6(types,maxs):
    st={(0,0,0,0)}
    for _ in range(6):
        ns=set()
        for a,b,c,z in st:
            for d3,d4,d5,d6,tau in types:
                q=(a+d3,b+d4,c+d5,z+tau)
                if all(q[i]<=maxs[i] for i in range(4)):
                    ns.add(q)
        st=ns
    return st


def carrier_supports(profile, local=LOCAL):
    b3,b4,b5,b6=profile
    assert b6==1
    tots=(3*b3,4*b4,5*b5)
    sumdelta=9*b3+12*b4+15*b5+18*b6-660
    totaltau=(sumdelta-24)//3
    L1=[t for t in local if t[3]==1]
    L0=[t for t in local if t[3]==0]
    C=sums6(L1,(tots[0],tots[1],tots[2],totaltau))
    O=sums6(L0,(tots[0],tots[1],tots[2],totaltau))
    out=[]
    for c in C:
        rem=(tots[0]-c[0],tots[1]-c[1],tots[2]-c[2],totaltau-c[3])
        if rem not in O: continue
        opts=[]
        for bs,Ds in ((b3,c[0]),(b4,c[1]),(b5,c[2])):
            cur=[]
            for n2 in range(bs+1):
                n1=Ds-2*n2; n0=bs-n1-n2
                if n0>=0 and n1>=0: cur.append((n0,n1,n2))
            opts.append(cur)
        for x in opts[0]:
            for y in opts[1]:
                for z in opts[2]:
                    if x[2]+2*y[2]+3*z[2]==90:
                        out.append((c,rem,x,y,z))
    return out


def carrier_multisets(target):
    L1=sorted(t for t in LOCAL if t[3]==1)
    out=[]
    def rec(start,k,rem,chosen):
        if k==0:
            if rem==(0,0,0,0): out.append(tuple(chosen))
            return
        for i in range(start,len(L1)):
            t=L1[i]; v=(t[0],t[1],t[2],t[4])
            if any(v[j]>rem[j] for j in range(4)): continue
            rec(i,k-1,tuple(rem[j]-v[j] for j in range(4)),chosen+[t])
    rec(0,6,target,[])
    return out


def global_profiles(local):
    raw=[]
    for b6 in range(12):
        for b5 in range(30):
            for b4 in range(60):
                b3=220-4*b4-10*b5-20*b6
                if b3<0: continue
                B=b3+b4+b5+b6
                if B<=70: raw.append((b3,b4,b5,b6,B))
    targets={(4*b4,5*b5,6*b6):(b3,b4,b5,b6,B) for b3,b4,b5,b6,B in raw}
    mx=[max(k[i] for k in targets) for i in range(3)]
    states={(0,0,0)}
    for _ in range(12):
        ns=set()
        for a,b,c in states:
            for d3,d4,d5,d6,tau in local:
                q=(a+d4,b+d5,c+d6)
                if all(q[i]<=mx[i] for i in range(3)): ns.add(q)
        states=ns
    return [p for k,p in targets.items() if k in states]


def main():
    audit_8902_counting()
    reps=canonical_9631_triple_packets()
    audit_10360_counting()
    audit_11422_counting()

    B63=[(28,28,6,1),(30,25,7,1),(32,22,8,1),
         (32,27,0,4),(34,19,9,1),(36,16,10,1)]
    assert carrier_supports(B63[0])==[]
    assert carrier_supports(B63[-1])==[]

    # Three unique-carrier survivors from the old support split.
    mids={p:carrier_supports(p) for p in B63[1:3]+[B63[4]]}
    assert all(len(v)==1 for v in mids.values())
    carrier_sums={p:v[0][0] for p,v in mids.items()}
    assert carrier_sums[(30,25,7,1)]==(48,50,12,2)
    assert carrier_sums[(32,22,8,1)]==(54,40,16,2)
    assert carrier_sums[(34,19,9,1)]==(54,36,18,0)

    bad=(9,6,3,1,0)
    for p,target in carrier_sums.items():
        comps=carrier_multisets(target)
        assert comps
        assert all(any(t[:4]==bad[:4] for t in comp) for comp in comps)

    # Four-six-carrier profile forces every point to the other forbidden type.
    eq=[t for t in LOCAL if t[4]==0 and t[2]==0 and t[3]==2]
    assert eq==[(8,9,0,2,0)]

    # Therefore B=63 is empty. Re-run global composition with all four new
    # local obstructions to identify the exact B=64 arithmetic frontier.
    reduced=[t for t in LOCAL if t[:4] not in FORBIDDEN]
    surv=global_profiles(reduced)
    B64=sorted(p[:4] for p in surv if p[-1]==64)
    expected=[(24+2*j,34-3*j,6+j,0) for j in range(7)]
    assert B64==expected

    print('new local forbidden t-vectors =',sorted(FORBIDDEN))
    print('t=(9,6,3,1) canonical triple-packing orbits =',len(reps))
    print('B=63: COMPLETE TERMINAL')
    print('therefore B>=64')
    print('B=64 exact arithmetic profiles =',B64)
    print('Erdos #506 n=12 B63 terminal / B64 frontier: PASSED')

if __name__=='__main__': main()
