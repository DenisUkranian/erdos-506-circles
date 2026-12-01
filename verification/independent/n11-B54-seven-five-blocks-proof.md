# Independent n11 B54 terminal with seven five-blocks

## Statement and explicit finite input

For eleven distinct real Euclidean points, neither all collinear nor all concyclic, with at most forty proper circles, the generalized-circle profile

    (b3,b4,b5,b6)=(31,16,7,0)

is impossible. This proof replaces the unreproducible retained seven-five-block census. It does not use its orbit counts, 138 line families, particular SAT witnesses, or projective-class coverage claims.

Besides Melchior and Langer, the proof uses precisely these two general eleven-line exclusions:

    There is no real projective eleven-line arrangement with
    (t2,t3,t4,t5)=(4,15,1,0) or (7,10,3,0),
    and no vertices of multiplicity at least six.               (E)

Both are in the corrected `verification/n12/local/n12_impossible22.tsv` (the legacy filename is not its current row count). They are general line-arrangement statements, not consequences of f(12)=51. The accompanying dedicated verifier rebuilds their rooted search domains and runs all 16+34=50 jobs against a freshly compiled `verification/n12/local/root_allowable.cpp`. It reads no retained YES/NO summary or candidate table.

The first exclusion also follows independently from Cuntz's complete eleven-line simplicial classification: its only non-near-pencil row of maximum multiplicity at most four is (7,8,4). This classification is an optional corroboration, not needed when both generic rooted searches are used.

## 1. Local and restored-centre budgets

A block is the full selected-point set on one line or proper circle containing at least three selected points. The profile has B=54 and maximum block size five. Let ell_s count rich line blocks, and q<=40 the proper circles.

At p, inversion of the other ten points gives a noncollinear configuration with at most four collinear. If d3,d4,d5 count original blocks through p, then

    d3+3*d4+6*d5=45,
    sigma_p=d3-d5-3>=0.

Langer gives the integer incidence bound 2*d3+3*d4+4*d5>=44, since 10*(10+3)/3=130/3 and 4<=2*10/3. It follows that 3*d4+8*d5<=46, hence d5<=5.

Restore the inversion centre. The nonnegative Melchior slack becomes

    kappa_p=10+sigma_p-3*r3(p)-4*r4(p)-5*r5(p),

where r_s(p) counts original rich lines of size s through p. This is the direct radial-direction identity proved in the other restored-centre notes.

Here K=sum sigma_p=3*31-5*7-33=25. Let Q=sum kappa_p and e=40-q>=0. Since L=B-q=14+e,

    Q+9*e+7*ell4+16*ell5=9.                        (1)

Therefore ell5=0 and the only numerical cases are

    (e,ell4,Q)=(1,0,0), (0,0,9), or (0,1,2).        (2)

At every point,

    kappa_p = 1-d5(p)-r4(p) modulo three.           (3)

## 2. Degree moments and residue bounds

Let a_j count points on exactly j of the seven five-blocks, for 0<=j<=5. Then

    sum a_j=11,
    sum j*a_j=35,
    I:=sum C(j,2)*a_j<=2*C(7,2)=42.                 (4)

Using these equalities,

    6*a0+3*a1+a2+a5=I-39<=3.

In particular a0=0. The degree sum then gives

    a4=2+2*a1+a2-2*a5,
    a3=9-3*a1-2*a2+a5.                             (5)

Let f(j) be the least nonnegative residue of 1-j modulo three and put R=sum f(j)*a_j. Since f=(1,0,2,1,0,2), equations (5) imply

    R=9-3*a1+3*a5>=6,                              (6)

because 3*a1+a2+a5<=3.

If ell4=0, (3) gives Q>=R. If ell4=1, four points have r4=1 and every other point has r4=0. Shifting the least nonnegative residue by minus one decreases it by at most one, so Q>=R-4.

Thus (e,ell4,Q)=(1,0,0) is already impossible by R>=6.

## 3. The no-four-line case

Suppose ell4=0 and Q=9. Then R<=9, so a5<=a1.

If a1=0, then a5=0, a2<=3 and a3=9-2*a2>=3. If a1=1, the inequality 3*a1+a2+a5<=3 forces a2=a5=0 and a3=6. These exhaust the possibilities. There are therefore at least three points of five-degree d5=3.

At each such point, (3) says kappa_p is a nonnegative integer congruent to one modulo three. If kappa_p=1, examine its restored eleven-point configuration. No original four- or five-point line exists, so its four-point spanned lines are exactly the original five-blocks through p: t4=d5=3. Its lines have size at most four. Melchior slack one gives t2=t4+4=7, and the eleven-point pair identity gives

    t3=(55-t2-6*t4)/3=10.

Projective duality would produce the forbidden eleven-line row (7,10,3,0) from (E). Therefore every degree-three point has kappa_p>=4. At least three such points force Q>=12, contradicting Q=9.

## 4. The one-four-line case

Suppose ell4=1 and Q=2. From Q>=R-4 and (6), equality R=6 is necessary. Equations (4)--(6) then force

    (a0,a1,a2,a3,a4,a5)=(0,1,0,6,4,0).

To achieve Q=R-4, all four points of the four-line must reduce the residue by exactly one. The only degrees present are one, three and four. Degrees one and four have residue zero, and adding r4=1 changes it to two, increasing it. Hence the four-line consists of four degree-three points. In particular the unique degree-one point p is off that line, and equality in the residue sum forces kappa_p=0.

For its restored eleven-point configuration, t4=d5+r4=1. No line has more than four points. Slack zero gives t2=t4+3=4, and the pair identity gives t3=(55-4-6)/3=15. Duality therefore produces the other forbidden row (4,15,1,0), contradicting (E).

All cases in (2) have been excluded, proving the profile terminal.

## 5. Why the two finite exclusions are general and complete

For a hypothetical real projective arrangement of eleven lines with specified row t, choose any arrangement line as the line at infinity. If it contains a_s intersection points of multiplicity s, then

    a2+2*a3+3*a4+4*a5=10,
    0<=a_s<=t_s.

The other ten affine lines form parallel groups of sizes s-1. The runner enumerates every integer tuple a satisfying these equations and every cyclic order of those group sizes, modulo rotation and reversal. Because only multiplicities are prescribed, lines within each parallel group may be labelled in their initial sweep order. No fixed incidence system or particular labelling is being imposed.

The root arrangement uses the within-group pair crossings once in the initial permutation. The remaining event counts are exactly t_s-a_s. Their weighted pair count, together with those initial inversions, equals C(10,2)=45; the runner and solver both check this.

Choose a generic affine sweep direction. Every remaining multiple intersection gives an adjacent increasing-block reversal. The solver branches over every such block of each remaining event size. Its only pruning tests are:

* a necessary per-wire subset-sum condition on its remaining pair crossings;
* memoization of the current permutation and all remaining event counts;
* simultaneous reversal/complement symmetry, which preserves the transition rule and final reversed permutation.

The heuristic move score changes order only; it does not delete moves. A negative result is accepted only after exhaustive search returns the designated NO exit status with a NO result line. Usage errors, inconsistent event budgets and compilation failures are not accepted as impossibility.

The source receives only the wire count, group sizes and remaining event counts. It reads no n12 global profile, no circle coordinates, no degree-vector list and no retained proof result. Therefore its complete NO answers prove the general arrangement exclusions (E), which can be used here without assuming any n12 theorem.

## Verification boundary

This is an ordinary geometric proof with two finite pseudoline-search inputs. It removes the missing seven-five-block orbit-census dependency. The accompanying verifier independently checks the integer degree cases and replays all fifty general rooted jobs. It does not constitute a Lean formalization of the sweep theorem, inversion, Melchior or Langer.
