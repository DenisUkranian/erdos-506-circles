# A short independent proof that f(15)=85

This proof uses only inversion, elementary circle intersections, the real Melchior inequality, and Langer's incidence inequality. It does not use any finite orbit census, local classification, Cuntz's theorem, Wrona's proof, or the n12/n13 theorems. Its decisive step is one exact linear identity.

## 1. Reduction to blocks of size at most seven

Let S be fifteen distinct real Euclidean points, not all collinear and not all on a proper circle. Let q count the distinct proper circles containing at least three selected points. Suppose q<=84.

A generalized-circle block is the full intersection of S with a line or proper circle containing at least three selected points. Let b_s count blocks of size s, ell_s count the line blocks, B=sum b_s, and L=sum ell_s. Thus B=q+L. Every triple is in exactly one block.

For a proper circle carrying m selected points and r=15-m points outside, the carrier-pair bound is

    q>=1+r*C(m,2)-C(r+1,2)*floor(m/2).

For a line carrier the corresponding bound is r*C(m,2)-C(r,2)*floor(m/2), which is at least as large for the relevant values. The proper-circle bounds for m=8,...,14 are, respectively,

    85, 133, 151, 171, 163, 139, 85.

Every bound is at least 85, and a block of size 15 violates admissibility. Therefore all blocks have size at most seven. The triple partition is

    T:=b3+4*b4+10*b5+20*b6+35*b7=455.                 (1)

The carrier bound is elementary: circles formed by a fixed outside point and two carrier points are distinct; at most floor(m/2) pairs are collinear; for two outside points, their common circles use disjoint carrier pairs and number at most floor(m/2). The pairwise inclusion-exclusion lower bound then gives the formula.

## 2. Local inequalities and their global sums

For p in S, invert the other fourteen points about p. The resulting set is noncollinear, since otherwise S would lie on one generalized circle. Its spanned lines contain at most six inverted points. The local multiplicities are d_s(p), the numbers of original size-s blocks through p.

Melchior gives

    sigma_p=d3(p)-d5(p)-2*d6(p)-3*d7(p)-3>=0.

Langer's hypothesis is satisfied because 6<=2*14/3. The local line incidence count is an integer at least 14*(14+3)/3=238/3, hence at least 80. Thus

    lambda_p=2*d3(p)+3*d4(p)+4*d5(p)+5*d6(p)+6*d7(p)-80>=0.

Summing over all fifteen points gives

    K:=sum sigma_p=3*b3-5*b5-12*b6-21*b7-45>=0,
    A:=sum lambda_p=6*b3+12*b4+20*b5+30*b6+42*b7-1200>=0.  (2)

The integer rounding to 80 is essential and follows before summing. It is not a rounding of the global aggregate.

## 3. Restore the inversion centre

Restore p to the fourteen inverted points. This set is still noncollinear. Let kappa_p be its nonnegative Melchior slack, and let r_s(p) count original s-point rich lines through p.

An original radial rich line gains one inverted point when p is restored, lowering its Melchior weight by one. Each ordinary original direction gives a new two-point line, increasing that weight by one. The radial directions partition the other fourteen points. Therefore

    kappa_p=14+sigma_p-sum_{s=3}^7 s*r_s(p)>=0.

Summing and using L=B-q>=B-84 gives

    0<=sum kappa_p
      =210+K-sum_{s=3}^7 s^2*ell_s
      <=210+K-9*(B-84).

Hence

    U:=210+K-9*(B-84)
      =921-6*b3-9*b4-14*b5-21*b6-30*b7>=0.          (3)

This identity is derived directly from the geometry; no enumerated local domain is an input.

## 4. One exact contradiction

Expanding (2)--(3) and using (1) gives

    10*K+20*A+30*U+23*b3+2*b4+10*b6+25*b7
      =3180-7*T
      =-5.

Every term on the left is nonnegative. This is impossible. Therefore q>=85.

## 5. Attainment

Take fourteen points on the unit circle in seven distinct antipodal pairs, and add the centre. There are seven collinear pairs through the centre. Every other pair determines a different proper circle through the centre, and the carrier circle contributes one more. Thus the number of proper circles is

    1+C(14,2)-7=85.

The set is admissible, so f(15)=85.

## Inputs and verification boundary

The external inputs are real Melchior and Langer in the point-line form stated as Theorem 1.1 of Frank de Zeeuw, *Spanned Lines and Langer's Inequality*, arXiv:1802.08015. All their applicability hypotheses are checked above. The accompanying dependency-free Python verifier checks the carrier arithmetic, exact rational rounding, and every coefficient of the contradiction identity. It does not purport to formalize inversion or prove the external incidence theorems.

This new proof bypasses the older n15 finite orbit/certificate chain. It does not retroactively verify the completeness of any archived enumeration.
