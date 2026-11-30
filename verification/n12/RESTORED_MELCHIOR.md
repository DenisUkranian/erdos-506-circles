# A restored-centre Melchior replacement for the n=12 terminals

## Status and exact scope

This note gives a mathematical replacement for the erroneous fixed-initial-order allowable-sequence tests. Together with the corrected local classification and the complete corrected degree enumeration, it excludes all 25 profiles in the inherited n=12 frontier. No block-packing terminal or allowable-sequence test on a fixed labelled structure is used in this replacement.

The reduction to those 25 profiles remains an explicit earlier dependency. The note does not silently reprove the inherited B<=66 terminals or the rank and structural reductions that produced that frontier. A separate investigation is considering whether the new inequality also replaces those earlier dependencies.

Assume that S is a set of twelve distinct real Euclidean points, neither all collinear nor all concyclic, with at most 50 determined proper circles. The inherited carrier reduction gives maximum generalized-circle block size at most six. A generalized-circle block is the full intersection of S with a line or a proper circle, of size at least three. Let b_s be the number of size-s generalized blocks, ell_s the number of size-s line blocks, B=sum b_s, L=sum ell_s, and q=B-L. For a point p, let d_s(p) and ell_s(p) be the corresponding local degrees.

The triple partition gives

    b3 + 4 b4 + 10 b5 + 20 b6 = 220.

## 1. Restoring the centre after inversion

Fix p in S, apply a Euclidean inversion with centre p to S minus p, and call the resulting eleven-point set T. It is noncollinear: otherwise inversion would put all of S on a line or a circle through p, contrary to admissibility.

Every line determined by T corresponds uniquely to a generalized-circle block of S through p. A block of size s corresponds to a line containing s-1 points of T. Thus the Melchior slack of T is

    sigma_p = d3(p) - d5(p) - 2 d6(p) - 3 >= 0.

Now form the twelve-point set T union {p}. It is still noncollinear, so its Melchior slack, denoted kappa_p, is nonnegative as well.

The changes in the line census when p is restored can be counted exactly. A rich line of S through p containing s points gives a radial line of T with s-1 points; restoring p decreases its Melchior weight 3-r by one. An ordinary line of S through p gives a new two-point line and increases the weight by one. All other determined lines retain their multiplicities. If ell_2(p) counts the ordinary lines through p, the radial lines partition the other eleven points, so

    ell_2(p) + sum_{s=3}^6 (s-1) ell_s(p) = 11.

Consequently

    kappa_p = sigma_p + ell_2(p) - sum_{s=3}^6 ell_s(p)
            = 11 + sigma_p - sum_{s=3}^6 s ell_s(p) >= 0.       (R)

This is the ordinary real-projective Melchior inequality applied to two explicitly defined noncollinear point sets, using point-line duality. It is independent of the local candidate table and therefore does not exclude the realizable row (7,8,4,0).

Summing over the twelve selected points yields the exact identity

    Q := sum_p kappa_p
       = 132 + K - 9 ell3 - 16 ell4 - 25 ell5 - 36 ell6,
    K := sum_p sigma_p = 3 b3 - 5 b5 - 12 b6 - 36.              (G)

Since q<=50, L>=B-50. Since Q>=0, a necessary condition is

    0 <= Q <= U - 7 ell4 - 16 ell5 - 27 ell6,
    U := 132 + K - 9(B-50).                                  (U)

No assertion that an arbitrary wiring arrangement is Euclidean is required.

## 2. Apply the bound to the inherited frontier

Write k=b5. The 25 inherited profiles and their bounds are:

| Layer | Profile (b3,b4,b5,b6) | k range | U |
|---|---|---|---|
| B=67 | (16+2k, 51-3k, k, 0) | 6,...,12 | k-9 |
| B=68 | (28+2k, 38-3k, k, 2) | 0,...,6 | k-6 |
| B=69 | (24+2k, 44-3k, k, 1) | 1,...,11 | k-15 |

It follows immediately that all B=69 profiles, all B=68 profiles with k<=5, and all B=67 profiles with k<=8 are impossible. In particular the whole B=68 special profile (28,38,0,2), for all three intersections of its six-blocks, is excluded by Q<=-6. This replaces the false B=68,r=2 rooted-star exclusion and also makes the other B=68,k=0 terminals unnecessary.

The corrected complete degree enumeration has no vectors for the remaining B=68,k=6 profile, for each of the three canonical intersections. This last statement remains a degree-enumeration dependency; it is not a claim inferred from the mere emptiness of a supplied file.

## 3. The remaining B=67 profiles

For k=9,10,11,12, the upper bound U=k-9 is between zero and three. Equation (U) forces ell4=ell5=ell6=0. It also forces L=17: increasing L by one would subtract nine from Q. Thus every rich line has exactly three points, and

    kappa_p = 11 + sigma_p - 3 ell3(p).

The local pair identity, with d6(p)=0, gives

    d3(p) + 3 d4(p) + 6 d5(p) = 55,

so d3(p)=1 modulo 3. Hence sigma_p=1-d5(p) modulo 3 and

    kappa_p = -d5(p) modulo 3.

Define rho(d) as the least nonnegative residue of -d modulo 3. Nonnegativity of kappa_p then implies the necessary inequality

    sum_p rho(d5(p)) <= sum_p kappa_p <= k-9.                 (C)

The corrected complete degree enumeration gives the following exact minima:

| k | Corrected five-degree vectors | Minimum sum rho(d5) | Allowed upper bound |
|---|---:|---:|---:|
| 9 | 218 | 15 | 0 |
| 10 | 230 | 13 | 1 |
| 11 | 71 | 14 | 2 |
| 12 | 7 | 12 | 3 |

Every vector violates (C). For k=12, the seven vectors consist of a copies of 4, 12-2a copies of 5, and a copies of 6, for a=0,...,6. Their residue sum is identically 2a+(12-2a)=12. Thus all seven corrected special vectors are excluded, including the original all-five vector. No line-skeleton enumeration or initial-order normalization is needed.

## 4. Consequence and remaining dependencies

The corrected 25-profile route now has a short terminal proof: the restored-centre inequality, the degree-empty B=68,k=6 case, and the four residue checks above. Combined with a sound earlier reduction to that frontier and a sound complete corrected local/degree enumeration, it proves q>=51. The standard eleven-on-a-circle plus one interior-point construction supplies q<=51, hence f(12)=51.

The local repair must retain (7,8,4,0), use the compatible nonnegative local slack 3*sum(d)-57 and total slack 3*inc-684, and preserve the separate justification excluding the other omitted high local rows from these 25 profiles. The additional locally impossible row (12,1,5,1) must have its fresh rooted classification included. Those obligations are not replaced by (R).

The companion `verify_restored_frontier.py` checks the stated arithmetic against all 39 corrected degree tables (25 profiles, with three six-block intersection types when B=68). It verifies the 37,850 vectors and the residue minima; it is a checker of the resulting finite certificate, not a substitute for proving enumeration completeness.

The identity (R) was suggested by the independently developed formalization in `Erdos506/Block/SignedRows.lean` (`restoredKappa`) and `Erdos506/V1/UniversalRows.lean`. Its geometric derivation is given above in full, so this repair does not take a precompiled Lean endpoint as an unexamined premise. The formalization and this derivation must use the same proper-circle and admissibility conventions.
