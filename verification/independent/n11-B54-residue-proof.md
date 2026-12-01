# Independent n11 B54 terminals with four, five or six five-blocks

## Statement and scope

For eleven distinct real Euclidean points, neither all collinear nor all concyclic, suppose there are at most forty proper circles. The following generalized-circle profiles are impossible:

    (b3,b4,b5,b6)=(25,25,4,0), (27,22,5,0), (29,19,6,0).

These are the B=54 profiles with k=b5 in {4,5,6}. The argument replaces their finite support/line-family classification by two elementary residue inequalities. It does not establish other n11 reductions or certify any retained enumeration retroactively.

The only external mathematical inputs are real Melchior and Langer. No Cuntz classification, local forbidden-row list, stored orbit representative or finite search is required.

## 1. Global and local budgets

A generalized-circle block is the full selected-point set on a line or proper circle containing at least three selected points. Its size in these profiles is at most five. Let q<=40 be the proper-circle count and ell_s the number of s-point line blocks. Every triple belongs to exactly one block. With B=54 and k=b5,

    b3=17+2*k, b4=37-3*k.

Invert the other ten points about an arbitrary selected p. The image is noncollinear. If d3,d4,d5 are the numbers of original blocks through p, they count the lines with respectively two, three and four inverted points. Thus

    d3+3*d4+6*d5=45,
    sigma_p=d3-d5-3>=0.

The inverted set has at most four collinear points, so Langer applies. Its integer line-incidence count is at least ceil(130/3)=44. Therefore

    90-3*d4-8*d5>=44,

and d5<=5.

Restore the inversion centre. Let r_s(p) count the original s-point rich lines through p. The restored configuration is still noncollinear. Its nonnegative Melchior slack is

    kappa_p=10+sigma_p-3*r3(p)-4*r4(p)-5*r5(p)>=0.

The identity follows by examining the radial directions: every original rich radial line gains one selected point and loses one Melchior unit; every original ordinary direction supplies one new two-point line. The radial directions partition the ten other original points.

Summing over p gives K=sum sigma_p=18+k and

    Q:=sum kappa_p=110+K-9*ell3-16*ell4-25*ell5>=0.

Put e=40-q>=0. Since the number of rich lines is B-q=14+e, this is the exact budget

    Q+9*e+7*ell4+16*ell5=k+2.                       (1)

For k in {4,5,6}, the right side is at most eight. Consequently e=0, ell5=0 and ell4<=1. If ell4=0, Q=k+2. If ell4=1, which is possible in (1) only for k>=5, Q=k-5.

## 2. Two elementary residue inequalities

Let a_j count the points on exactly j of the k five-blocks, for 0<=j<=5. Their incidence count is 5*k, and distinct five-blocks meet in at most two points. Hence

    sum a_j=11,
    sum j*a_j=5*k,
    I:=sum C(j,2)*a_j<=2*C(k,2)=k*(k-1).             (2)

Let f(j) be the least nonnegative residue of 1-j modulo three. Its values for j=0,...,5 are (1,0,2,1,0,2). The following inequalities are checked directly at these six integers:

    f(j)>=5*j-5-3*C(j,2),
    f(j)>=2*j-2-C(j,2).

Put R=sum f(j)*a_j. Summing yields

    R>=25*k-55-3*I,
    R>=10*k-22-I.                                  (3)

In fact the exact second identity is

    R=10*k-22-I+3*a0+a2+4*a5.                      (4)

Thus (2)--(3) give R>=9 for k=4, R>=10 for k=5, and R>=8 for k=6.

## 3. Comparing the residues with the restored slack

The local pair identity gives sigma_p=42-3*d4(p)-7*d5(p). Since ell5=0,

    kappa_p = 1-d5(p)-r4(p) modulo three.

If ell4=0, nonnegativity implies Q>=R. If ell4=1, then r4(p)=1 at exactly four points and zero at the other seven. At any point, replacing f(j) by f(j+1) decreases the least nonnegative residue by at most one. Therefore Q>=R-4.

For k=4, (1) requires ell4=0 and Q=6, whereas Q>=R>=9. Contradiction.

For k=5, ell4=0 would give Q=7 but Q>=10. The case ell4=1 would give Q=0 but Q>=10-4=6. Both are impossible.

For k=6, ell4=1 would give Q=1 but Q>=8-4=4. Thus only ell4=0 remains, and Q=8 forces R=8.

## 4. The last equality case is excluded by parity

For k=6, identity (4) and I<=30 imply that R=8 is possible only if

    I=30 and a0=a2=a5=0.

Together with sum a=11 and sum j*a=30, the moment equality gives

    (a0,a1,a2,a3,a4,a5)=(0,2,0,8,1,0).

For clarity, the remaining equations are a1+a3+a4=11, a1+3*a3+4*a4=30 and 3*a3+6*a4=30; their unique solution is a1=2,a3=8,a4=1.

Since I=2*C(6,2), every pair of the six five-blocks intersects in exactly two points. Choose one of the four blocks containing the unique degree-four point. Its total intersections with the other five blocks is 5*2=10. The degree-four point contributes three to this total. Every other selected point has five-degree one or three and therefore contributes zero or two. The total is odd, contradicting 10.

This excludes the final case and proves all three stated profile terminals.

## Verification boundary

The accompanying dependency-free script checks the carrier-profile identities, the local integer incidence threshold, all six residue coefficients, every feasible degree histogram under (2), and the final equality/parity case. The proof above establishes the reductions without requiring an enumeration. It is independent of the original first-SAT engine and of the completeness of `small_orbit_reps.txt`.
