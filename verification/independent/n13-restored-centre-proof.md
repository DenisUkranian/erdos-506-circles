# A short independent proof that f(13)=61

Status: replacement derivation checked during the 1 December 2026 fresh audit; independent mathematical review remains welcome. This document does not use the removed Wrona formalization, the n12 theorem, the 214-row n13 table, the 41 local searches, or any retained n13 enumeration result. Its external inputs are the real Melchior inequality, Langer's incidence inequality, and the twelve-line part of Cuntz's classification of real simplicial arrangements.

## 1. Setup and elementary bounds

Let S be thirteen distinct real Euclidean points, not all collinear and not all on one proper circle. Let q count its distinct proper circles containing at least three selected points. Suppose, for contradiction, that q<=60.

A generalized-circle block is the full intersection of S with a line or proper circle containing at least three selected points. Let b_s count blocks of size s; let ell_s count those that are lines. Distinct blocks intersect in at most two points, and every triple lies in exactly one block. Put B=sum b_s and L=sum ell_s, so B=q+L.

If m selected points lie on one proper-circle carrier and r=13-m lie off it, the standard carrier-pair union bound is

    q >= 1 + r*C(m,2) - C(r+1,2)*floor(m/2).

For a line carrier the bound is r*C(m,2)-C(r,2)*floor(m/2), which is stronger here. The proper-circle bounds for m=7,8,9,10,11,12 are 64,81,105,106,96,61. All exceed 60. The case m=13 is forbidden by admissibility. Thus all blocks have size at most six, and

    b3+4*b4+10*b5+20*b6=286.                         (1)

For completeness, the carrier bound follows because an outside point loses at most floor(m/2) carrier pairs to collinearity, while two outside points have at most floor(m/2) common resulting circles: their carrier pairs form a matching. Inclusion-exclusion truncated after pairwise intersections is a valid lower bound. The carrier itself supplies the extra one.

Also b6<=4. Otherwise choose five six-blocks. Their point degrees total 30. Among thirteen nonnegative integer degrees with sum 30, convexity gives sum C(e_p,2)>=21 (nine degrees two and four degrees three). Pairwise block intersections give the contradictory upper bound 2*C(5,2)=20.

## 2. The exact local inputs

Fix p in S and invert the other twelve points about p. The image is noncollinear, since otherwise S would lie on a single generalized circle through p. Let (d3,d4,d5,d6) be the numbers of original blocks through p of the indicated sizes. These are exactly the numbers of lines containing respectively two, three, four and five inverted points. Thus

    d3+3*d4+6*d5+10*d6=66.

Define the local slacks

    sigma = d3-d5-2*d6-3,
    lambda = 2*d3+3*d4+4*d5+5*d6-60.

Melchior gives sigma>=0. Langer gives lambda>=0: the inverted set has twelve points and at most five collinear, which is below the required cap 2*12/3=8; its line incidence count is at least 12*(12+3)/3=60.

If sigma=0, the dual twelve-line projective arrangement is simplicial. Cuntz's complete classification has the three non-near-pencil twelve-line rows

    (6,15,0,0,1), (8,10,3,1), (9,7,6).

The first has an intersection of multiplicity six, excluded by our maximum of five. A near-pencil has an elevenfold intersection and is excluded too. Therefore the only possible four-tuples in our case are

    (8,10,3,1) or (9,7,6,0).                         (2)

For both, lambda=3. If sigma>0, then sigma+lambda is positive and

    sigma+lambda=3*(d3+d4+d5+d6-21)

is an integer multiple of three. Consequently, at every p,

    sigma+lambda>=3;                                (3)
    d6>=2 implies sigma>=1.                         (4)

These are the only consequences of Cuntz used in the proof.

Primary references: Michael Cuntz, *Simplicial Arrangements with up to 27 Lines*, arXiv:1108.3000, Theorem 1.1 and the Section 5 table (printed page 15, rows (12,1)--(12,3)); Frank de Zeeuw, *Spanned Lines and Langer's Inequality*, arXiv:1802.08015, Theorem 1.1. The argument uses these published mathematical results as inputs; it does not reprove their classifications or algebraic-geometric foundations.

## 3. Restore the inversion centre

After inversion at p, restore p to the twelve-point inverted configuration. It remains noncollinear, so its Melchior slack kappa_p is nonnegative.

An original rich line of size s through p is radial. Before restoration it contains s-1 inverted points; after restoration it contains s. Its Melchior weight 3-j therefore decreases by one. An ordinary original line through p instead produces a new two-point line, increasing the weight by one. If r_s(p) counts original s-point rich lines through p, the radial directions partition the other twelve points. Hence

    kappa_p=12+sigma_p-sum_{s=3}^6 s*r_s(p)>=0.       (5)

Put K=sum_p sigma_p and A=sum_p lambda_p. Counting point-block incidences gives

    K=3*b3-5*b5-12*b6-39>=0,
    A=6*b3+12*b4+20*b5+30*b6-780>=0,
    K+A>=39.                                        (6)

Summing (5) gives

    0<=sum_p kappa_p=156+K-sum_{s=3}^6 s^2*ell_s.

Since s^2>=9 and L=B-q>=B-60, this implies

    U:=156+K-9*(B-60)>=0.                            (7)

No numerical candidate list is used in deriving (5)--(7).

## 4. Two remaining integer profiles, without a search

Write k=b5 and h=b6, with 0<=h<=4. From (1),

    b4=(286-B-9*k-19*h)/3,
    b3=(4*B-286+6*k+16*h)/3.

Substituting into (6)--(7) yields the necessary inequalities

    K=4*B-325+k+4*h>=0,
    K+A=8*B-533-3*k-10*h>=39,
    U=371-5*B+k+4*h>=0.                             (8)

The first two imply 20*B>=1547-2*h>=1539, so B>=77. The last two imply 7*B<=541+2*h<=549, so B<=78.

If B=77, the first two inequalities require 2*h>=7, hence h=4. But (1) modulo three gives B+h=1 modulo three, whereas 77+4=0 modulo three. Thus B cannot be 77.

If B=78, the last two inequalities require 2*h>=5, hence h>=3. The same congruence forces h=4. Then U>=0 gives k>=3, while K+A>=39 gives k<=4. The only two profiles are therefore

| B | (b3,b4,b5,b6) | K | A | U |
|---|---|---|---|---|
| 78 | (36,35,3,4) | 6 | 36 | 0 |
| 78 | (38,32,4,4) | 7 | 32 | 1 |

The accompanying standard-library verifier independently exhausts every raw profile under (1), b6<=4 and the elementary B<=86 bound, and reproduces exactly these two possibilities. The algebra above establishes completeness without needing that enumeration.

## 5. Four six-blocks force K>=10

Let a_j be the number of selected points on exactly j of the four six-blocks, for 0<=j<=4. Then

    sum a_j=13,
    sum j*a_j=24,
    I:=sum C(j,2)*a_j<=2*C(4,2)=12.

Eliminating a1 and a2 gives

    I=11+a0+a3+3*a4.

Thus a4=0 and a0+a3<=1. Solving the two degree equalities leaves precisely

    (a0,a1,a2,a3,a4)=(0,2,11,0,0),
                       (1,0,12,0,0),
                       (0,3,9,1,0).

In particular at least ten points have d6>=2. By (4), each contributes at least one to K. Hence K>=10, contradicting K=6 or K=7 in the two profiles above.

Therefore q>=61.

## 6. Attainment

Take twelve points on the unit circle in six distinct antipodal pairs, together with its centre. There are six collinear carrier pairs through the centre. Every other pair gives a distinct proper circle through the centre, since two distinct circles cannot share three selected carrier points. The total is

    1+C(12,2)-6=61.

All triples either lie on the carrier, use the centre and one carrier pair, or are collinear. The configuration is admissible. Thus f(13)=61.

## Verification boundary

This is a conventional mathematical proof with named external theorems. It is independent of Wrona's all-n theorem and of the old n13 incidence searches. The small Python check confirms finite arithmetic identities and the remaining integer profiles; it is not a Lean proof of inversion, Melchior, Langer, or Cuntz's classification.
