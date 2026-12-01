# A short independent proof that f(14)=73

This proof uses inversion, elementary generalized-circle intersections, the real Melchior inequality, and Langer's incidence inequality. It does not use the withdrawn fourteen-point local classifier, the old quota searches, any finite orbit census, Cuntz's classification, Wrona's proof, or the n12/n13 theorems. The decisive step is a single exact linear identity.

## 1. Reduction to blocks of size at most seven

Let S be fourteen distinct real Euclidean points, not all collinear and not all on one proper circle. Let q count distinct proper circles containing at least three selected points. Suppose q<=72.

A generalized-circle block is the full intersection of S with one line or proper circle containing at least three selected points. Let b_s count size-s blocks and ell_s the line blocks among them. Put B=sum b_s and L=sum ell_s, so B=q+L. Every selected triple lies in exactly one block.

If one proper circle contains m selected points and r=14-m lie outside it, the elementary carrier-pair lower bound is

    q>=1+r*C(m,2)-C(r+1,2)*floor(m/2).

The line-carrier bound is r*C(m,2)-C(r,2)*floor(m/2). Its difference from the circle-carrier bound is r*floor(m/2)-1, which is nonnegative for the values used here.

For m=8,9,10,11,12,13, the circle-carrier bounds are respectively

    85, 121, 131, 136, 115, 73.

All exceed 72. A block of size fourteen violates admissibility. Hence every block has size at most seven, and the exact triple partition is

    T:=b3+4*b4+10*b5+20*b6+35*b7=364.                (1)

To justify the carrier bound: an outside point creates at least C(m,2)-floor(m/2) distinct proper circles from carrier pairs. The discarded collinear pairs are disjoint. For two outside points, any common circles use disjoint carrier pairs, since otherwise two distinct circles would share three points. Their intersection family therefore has size at most floor(m/2). The pairwise inclusion-exclusion lower bound, together with the carrier circle itself, gives the formula. For a line carrier no pair is discarded for collinearity with an outside point.

## 2. The local and aggregate slacks

Fix p in S and invert the other thirteen points about p. The result is noncollinear: a collinear image would put S on one generalized circle through p. It has at most six collinear points because all original blocks have size at most seven. Let d_s(p) count the original size-s blocks through p, or equivalently the inverted lines with s-1 selected points.

Melchior gives the nonnegative slack

    sigma_p=d3(p)-d5(p)-2*d6(p)-3*d7(p)-3>=0.

Langer applies because 6<=2*13/3. The local incidence count is an integer at least 13*(13+3)/3=208/3, hence at least 70. Thus

    lambda_p=2*d3(p)+3*d4(p)+4*d5(p)+5*d6(p)+6*d7(p)-70>=0.

Summing over the fourteen pivots yields

    K:=sum sigma_p=3*b3-5*b5-12*b6-21*b7-42>=0,
    A:=sum lambda_p=6*b3+12*b4+20*b5+30*b6+42*b7-980>=0.   (2)

The rounding to seventy is made separately in every local integer incidence count before summing.

## 3. Restore the inversion centre

Restore p to its thirteen inverted points. The resulting configuration remains noncollinear. Let kappa_p be its nonnegative Melchior slack, and let r_s(p) count original rich lines of size s through p.

Each original rich radial line gains one selected point, decreasing its Melchior weight by one. Each original ordinary direction instead gives a new ordinary line, increasing that weight by one. The radial directions partition the other thirteen points. Consequently

    kappa_p=13+sigma_p-sum_{s=3}^7 s*r_s(p)>=0.

After summing,

    0<=sum kappa_p
      =182+K-sum_{s=3}^7 s^2*ell_s
      <=182+K-9*(B-72),

because s^2>=9 and L=B-q>=B-72. Therefore

    U:=182+K-9*(B-72)
      =788-6*b3-9*b4-14*b5-21*b6-30*b7>=0.          (3)

No local candidate table or realizability search enters this derivation.

## 4. The exact contradiction

Expanding (2)--(3) and substituting (1),

    20*K+15*A+28*U+12*b5+18*b6
      =6524-18*T
      =-28.

Every quantity on the left is nonnegative. This is impossible. Therefore q>=73.

## 5. Attainment

Choose thirteen points on the unit circle consisting of six antipodal pairs in distinct directions and one additional point in a seventh direction. Add the centre as the fourteenth point.

Exactly six carrier pairs are collinear with the centre. Every other pair gives a distinct proper circle through the centre, and the carrier itself contributes one more. Thus the exact count is

    1+C(13,2)-6=73.

The set is admissible, proving f(14)=73.

## Inputs and audit boundary

The only external incidence inputs are real Melchior and Langer. Langer is used in the form of Theorem 1.1 of Frank de Zeeuw, *Spanned Lines and Langer's Inequality*, arXiv:1802.08015, with its collinearity hypothesis verified above. The dependency-free checker confirms all carrier values, exact rational rounding and coefficients of the final identity.

This new argument replaces the withdrawn fourteen-point computational route. The old doubled root-crossing budget and insufficiently justified root-order coverage remain errors in that old route; this proof does not certify their negative outputs or silently reuse them.
