# A complete repaired proof that f(12)=51

## Statement and proof inputs

Let S be twelve distinct points of the real Euclidean plane, neither all on one line nor all on one proper circle. Let q(S) count distinct proper circles containing at least three points of S. We prove q(S)>=51 and give an attaining construction.

The mathematical inputs are the real Melchior inequality, the stated form of Langer's incidence inequality, and Cuntz's complete eleven-line simplicial-arrangement classification. Their hypotheses and exact uses are stated below. The finite computations comprise a fresh rooted local classification, a complete integer dynamic program, and two fresh finite terminals. No earlier global reduction to B>=63 or B>=67, no fixed-initial-order test of a labelled incidence system, and no archived PASS marker is an input to this proof.

The supported executable route is `run_expensive.py`. The two decisive final stages are `verify_complete_domain.py` and `verify_complete_terminals.py`. The older numeric filenames and historical paths are retained for compatibility; their numbers are not the cardinalities of the repaired tables.

## 1. Elementary global bounds

A generalized-circle block is the full intersection of S with one line or one proper circle, containing at least three selected points. Write b_s for the number of size-s blocks, ell_s for the number of size-s line blocks, B=sum b_s and L=sum ell_s. Thus B=q+L. Distinct blocks intersect in at most two selected points. Each triple belongs to exactly one block: its unique line if collinear, and its unique proper circle otherwise.

### 1.1. A counterexample has no block of size at least seven

Suppose a carrier contains m selected points and r=12-m points lie outside it. If the carrier is a proper circle, each outside point p determines at least C(m,2)-floor(m/2) proper circles containing p and two carrier points. At most floor(m/2) pairs are collinear with p: those pairs are disjoint because a line meets the carrier circle at most twice. Every remaining pair gives a different circle, since a second circle meets the carrier at most twice.

For two outside points p and q, their common circles from these families number at most floor(m/2). Indeed, the associated carrier pairs are disjoint: two distinct circles cannot share p, q and a carrier point. The elementary union bound |union A_i|>=sum |A_i|-sum |A_i intersect A_j| therefore gives

    q >= 1 + r C(m,2) - C(r+1,2) floor(m/2).

The extra one is the carrier itself. For a line carrier there are no discarded collinear pairs, and the corresponding bound is

    q >= r C(m,2) - C(r,2) floor(m/2).

It is at least as strong, because its difference from the circle-carrier bound is r floor(m/2)-1>=0. Admissibility excludes m=12. The circle-carrier bounds for m=7,8,9,10,11 are respectively 61,73,85,76,51. Hence a counterexample q<=50 has maximum block size at most six.

The exact triple partition is now

    b3 + 4 b4 + 10 b5 + 20 b6 = 220.                         (1)

### 1.2. B<=70 and b6<=4

Through any selected point there are at most floor(11/2)=5 rich lines: each uses at least two other points, and distinct lines through the point share none of those other points. Thus 3L<=sum_p rich-line-degree(p)<=60. Consequently L<=20 and q<=50 implies B<=70.

If five size-six blocks existed, their point-degrees e_p would sum to 30. Convexity gives sum C(e_p,2)>=24, attained by six degrees two and six degrees three. But pairwise block intersections at most two give sum C(e_p,2)<=2 C(5,2)=20, a contradiction. Therefore b6<=4.

Together with (1), these bounds yield exactly 920 raw nonnegative integer profiles. The enumeration uses 0<=b4<=55, 0<=b5<=22 and 0<=b6<=4, sets b3 from (1), and retains b3>=0 and B<=70. These finite ranges contain every possibility.

## 2. Complete local universe

For p in S, let d_s(p) count size-s generalized blocks containing p. Invert S minus p about p. The resulting eleven points are noncollinear: a collinear image would put all of S on a generalized circle through p. Their line multiplicities t2,t3,t4,t5 equal d3,d4,d5,d6. In particular,

    d3 + 3 d4 + 6 d5 + 10 d6 = 55,                         (2)
    sigma_p := d3-d5-2d6-3 >= 0.                            (3)

Equation (3) is Melchior's inequality under point-line duality. The inverted set has at most five collinear points, so the usual hypothesis that no more than two thirds of its eleven points are collinear is satisfied. Langer's bound gives total point-line incidence at least 11(11+3)/3=154/3. Since it is an integer,

    2 d3 + 3 d4 + 4 d5 + 5 d6 >= 52.                       (4)

### 2.1. Exact equality-classification input

If sigma_p=0, the dual eleven-line real projective arrangement is simplicial. It is not a pencil, and its maximum intersection multiplicity is at most five. Cuntz's complete classification implies that the only possible multiplicity row is

    (d3,d4,d5,d6) = (7,8,4,0).                              (5)

The precise source is Michael Cuntz, *Simplicial Arrangements with up to 27 Lines*, Discrete & Computational Geometry 48 (2012), 682–701, DOI [10.1007/s00454-012-9423-7](https://doi.org/10.1007/s00454-012-9423-7). In [arXiv:1108.3000v1](https://arxiv.org/pdf/1108.3000v1), Theorem 1.1 states completeness; Figure 4 gives one stretchable eleven-line arrangement after removing near-pencils; the Section 5 table records its row (7,8,4). The near-pencil exception has a tenfold point and is excluded by the multiplicity-five cap here. Condition (5) is an explicit classification input, not an arithmetic consequence of (2)–(4).

The inequalities (2)–(4), with (5), have 155 nonnegative integer solutions. The program exhausts d6=0,...,5, d5=0,...,9 and d4=0,...,18 and obtains d3 from (2); those ranges follow directly from (2).

### 2.2. Local exclusions used in the repair

The fresh rooted classifier excludes the 23 rows in the legacy-named file `local/n12_impossible22.tsv`. Its added row is (12,1,5,1). The geometric row (7,8,4,0) is retained and has an explicit positive rooted witness.

The rooted negative searches concern unspecified arrangements with prescribed multiplicities. They are not fixed-label realizability tests. For any hypothetical eleven-line real projective arrangement, choose one line as the line at infinity. Its intersection multiplicities specify parallel groups of the other ten lines. All feasible group multiplicities, and all cyclic group orders up to rotation and reversal, are enumerated. Internal labels may be chosen within each parallel group because only the multiplicity data are prescribed. Sweeping the affine arrangement produces adjacent increasing-block reversals, one for each remaining multiple intersection. Each pair crosses exactly once, with the parallel-group pairs accounted for in the initial group reversals. The exhaustive DFS considers every such reversal. Its per-wire degree test is only a necessary bounded subset-sum condition; its memoized state consists of the current permutation and all remaining event counts. The simultaneous reversal/complement symmetry preserves the transition relation. Thus a complete NO answer for every root grouping rules out a real arrangement of the requested multiplicity type.

Four further rows are excluded by elementary real-projective arguments:

| Row | Geometric obstruction |
|---|---|
| (8,9,0,2) | Two fivefold pencils force two parallel transversals inducing a nonzero translation that preserves a finite four-point real set. |
| (9,6,3,1) | The exact six-triple packing has four symmetry types; the real coordinate cases require either an impossible line through the pencil centre or a^2-a+1=0. |
| (10,3,6,0) | The six fourfold points form a 3-by-3 connector grid; three further triple points would give three distinct affine maps between fixed three-point real sets, whose affine automorphism group has order at most two. |
| (11,4,2,2) | Both fourfold points would have to share the same two extra lines. |

Complete proofs are included in `foundation/01_B63_FOUNDATION/02_n12_B63_terminal_B64_frontier_2026-08-12.md`, Section 1, and their finite counting/orbit checks are freshly executed from its companion Python source. No global B>=64 conclusion from that file is used.

The 23 classifier rows and four geometric rows are 27 distinct rows. One classifier row, (4,15,1,0), was already removed by (5). Therefore these exclusions remove 26 of the 155 rows, leaving 129. The wider-domain proof uses all 129 rows. It does not rely on the more restricted corrected 97-row table.

## 3. Restore the inversion centre and apply Melchior again

Let T be the eleven-point inverted configuration at p, and now restore p to form T union {p}. This twelve-point set is still noncollinear. Write kappa_p for its Melchior slack. It is nonnegative.

If ell_s(p) is the number of size-s original line blocks through p, restoring p decreases the Melchior weight 3-r of each corresponding radial line by one. Each ordinary original line through p instead gives a new two-point line, increasing the weight by one. The radial lines partition the other eleven selected points, so

    ell_2(p) + sum_{s=3}^6 (s-1) ell_s(p) = 11.

Consequently the exact restored-centre identity is

    kappa_p = 11 + sigma_p - sum_{s=3}^6 s ell_s(p) >= 0.     (6)

This direct geometric derivation is independent of any finite candidate table. In particular it does not reproduce the erroneous omission of (7,8,4,0).

Define K=sum_p sigma_p and Q=sum_p kappa_p. Double-counting block and line incidences gives

    K = 3b3 - 5b5 - 12b6 - 36,
    Q = 132+K - 9 ell3 - 16 ell4 - 25 ell5 - 36 ell6.         (7)

Put e=50-q>=0. Then L=B-50+e, and (7) becomes

    Q + 9e + 7 ell4 + 16 ell5 + 27 ell6 = U,
    U := 132+K-9(B-50).                                     (8)

All quantities on the left are nonnegative. A negative U therefore excludes a profile.

The same identity is independently formalized as `restoredKappa` in `Erdos506/Block/SignedRows.lean`; its geometric nonnegativity is proved in `Erdos506/V1/RestoredPivot.lean`. The proof here uses the direct argument above and does not require an imported Lean endpoint.

## 4. A complete finite reduction: 920 -> 42 -> 13 -> 2

`verify_complete_domain.py` first forms all exact sums of twelve of the 129 retained local rows. It stores the sums of d5 and d6 as keys, and attainable sums of d4 as bits of an integer. A candidate global profile is retained precisely when the targets (4b4,5b5,6b6) are attainable. Equation (2) then automatically forces sum d3=3b3. This is a necessary local-composition condition; allowing arbitrary assignments to the twelve points only enlarges the domain.

Exactly 42 of the 920 raw profiles survive. Applying U>=0 leaves 13:

| B | Remaining profiles before the tagged DP |
|---|---|
| 64 | (28,28,8,0), (30,25,9,0), (32,22,10,0) |
| 65 | (24,39,0,2) |
| 66 | (28,33,4,1), (30,30,5,1), (32,27,6,1), (34,24,7,1), (36,21,8,1) |
| 67 | (34,24,9,0), (36,21,10,0), (38,18,11,0), (40,15,12,0) |

For these profiles U<=16<27, so (8) forces ell6=0. The program enumerates every nonnegative triple (e,ell4,ell5) with 9e+7ell4+16ell5<=U. Set Q=U-9e-7ell4-16ell5.

At each point it enumerates a retained row, a=ell4(p), b=ell5(p) and kappa_p in 0,...,Q. It uses 0<=a<=min(d4,ell4), 0<=b<=min(d5,ell5), and recovers

    ell3(p) = (11+sigma_p-4a-5b-kappa_p)/3.

This value must be a nonnegative integer no greater than d3. The radial arm bound is

    2 ell3(p)+3a+4b <= 11.                                  (9)

The second exact DP sums twelve such tagged rows. It tracks sum d5, sum d6, sum kappa, sum ell4(p), sum ell5(p), and the attainable sum sigma. Its targets are

    (5b5,6b6,Q,4ell4,5ell5,K).

The omitted sum d3 and sum d4 targets follow from (2), the definition of sigma, and (1). The omitted line-incidence target follows from (6)–(8): sum ell3(p)=3(B-50+e-ell4-ell5). Thus no independent equality is lost by the compressed state. Every state variable is nonnegative, so truncating a partial sum at its final target is safe.

Only two profiles survive:

| Profile | Surviving line-count parameters |
|---|---|
| B=65, (24,39,0,2) | (e,ell4,ell5)=(0,0,0) or (1,0,0) |
| B=66, (32,27,6,1) | (e,ell4,ell5)=(0,0,0) |

In the first case there are 15 or 16 rich lines, all triple lines. In the second there are exactly 16 rich lines, all triple lines. The two remaining profiles are handled below.

## 5. The B=65 terminal

### 5.1. Two disjoint six-carriers

Here b5=0 and K=12. Among the retained local rows with d5=0, the minimum sigma values for d6=0,1,2 are respectively 4,1,4. If the two six-blocks intersect in r points, there are r points of degree d6=2, 12-2r points of degree one, and r points of degree zero. Hence K>=12+6r. Therefore r=0, every point has sigma=1, and (2)–(3) force (d3,d4,d5,d6)=(6,13,0,1).

For a fresh independent finite check, the terminal runner executes `verify_n12_B65_five_fourpack.cpp` with b5=0 and r=0,1,2. It obtains one incidence survivor for r=0 and none for r=1,2. The geometric terminal is therefore invoked with its disjoint-carrier prerequisite established in the current run.

### 5.2. Complete chord-class and line-layer enumeration

Lift the points to the real projective quadric represented affinely by (x,y,x^2+y^2). Each generalized circle becomes a plane conic. The two distinct carrier planes meet in a projective line R, which contains none of the selected carrier points because their supports are disjoint. A 2+2 block occurs exactly when the corresponding two carrier chords meet at the same point of R.

Chord classes are matchings of sizes at most three on each six-set. Every carrier chord must participate: if a chord through a selected point were unused, that point could occur in at most 4*3=12 four-blocks, contrary to d4=13. Therefore the shared class sizes satisfy

    sum a_i=sum b_i=15,  sum a_i b_i=39,  1<=a_i,b_i<=3.

The fresh exact geometric verifier exhausts all solutions of these equations. There are four class-size tables. Three require four edge-disjoint perfect matchings on a six-set; the complete permutation-orbit enumeration gives one orbit, and its exact concurrency determinants force two normalized conic points to coincide.

The remaining table consists of three 3-by-3 and three 2-by-2 classes. All 360 labelled edge partitions yield four S6 orbits. With three conic parameters normalized to infinity, zero and one, the polynomial equations force collisions in three orbits. The remaining orbit has the unique admissible parameter values (4/3,2/3,2). All assertions of polynomial-ideal membership are checked by exact rational arithmetic. Such membership is a necessary consequence of the geometric determinant equations; no floating-point root decision is used.

There are 3!*3!=36 possible class gluings of two normalized carriers. The verifier constructs all their blocks and every maximum line clique. Two blocks can both be lines only when their supports intersect in at most one point; this necessary condition gives the line graph. The maximum clique census is 15 for six gluings, 13 for eighteen, and 12 for twelve. The six relevant gluings have exactly twelve maximum 15-line layers in total.

Every one of those twelve layers has twelve triple lines and three four-point lines. This contradicts the complete tagged reduction, which forces all rich lines to be triple lines. A 16-line layer does not exist even combinatorially. Thus B=65 is impossible.

As an independent geometric check, the original verifier also maps the twelve layers to one representative and verifies its projective obstruction. Its displayed incidences imply t*p(t)=0 with t!=0, where p(t)=t^4-3t^3+4t^2-2t+1. The fresh terminal checks both the original exact Sturm computation and the simpler identity

    12p(t)=3(2t^2-3t+1)^2+(3t-1)^2+8 > 0.

The main repaired proof already excludes these layers by their line sizes, so it does not depend on this additional coordinate normalization.

## 6. The B=66, b5=6 terminal

The unique six-block can be relabelled {0,...,5}. Every five- or four-block meets it in at most two points. `verify_n12_B66_carrier_five_fourpack.cpp` freshly enumerates all compatible six-element families of five-blocks, using only valid local caps and the carrier/outside permutation group S6 x S6.

For completeness of its normalization, choose a five-block with largest carrier intersection (zero, one or two), and use the carrier/outside permutations to send it to the canonical root. Each root is numerically smaller than every candidate of lower intersection. Subsequent pruning uses only the pointwise stabilizer of already chosen blocks: a lexicographically least full family in its orbit is never removed. This is a relabelling normalization of unknown block families, not an assertion about one initial wire order of a fixed structure.

Local-cap pruning is necessary: each point's four-degree cannot exceed its computed cap, and the total four-incidence is fixed. The four-block search is a clique search with pairwise support intersection at most two. Its greedy coloring partitions candidates into independent sets and therefore gives a rigorous upper bound on any extending clique. All remaining candidates are branched on; there is no timeout interpreted as impossibility.

The fresh census has 31,923 normalized five-families, 8,351 passing the local-cap check, and eight admitting a four-block packing. The exact completion program then enumerates every compatible four-block family for these eight inputs, checks the full local rows, and fills every uncovered triple as a size-three block. It obtains exactly 74 completions: 20 have maximum line clique 14 and 54 have maximum line clique 15.

An independent standard-library Python checker rechecks all 74 freshly generated completions: distinct blocks, the profile, every triple exactly once, all local rows, and the exact maximum line clique. It does not trust the C++ line-clique result. Since q<=50 and B=66 require L>=16, every completion is impossible. Hence this second and last profile is excluded.

## 7. Attainment and conclusion

Place eleven points on the unit circle: five antipodal pairs in five distinct directions, and one additional point in a sixth direction. Add the centre as the twelfth point. Exactly five carrier pairs are collinear with the centre. Each of the remaining C(11,2)-5=50 pairs determines a distinct proper circle through the centre, and there is the carrier itself. Thus q=51. The set is admissible.

Sections 1–6 exclude q<=50, so every admissible twelve-point configuration has at least 51 circles. The construction attains the bound. Therefore f(12)=51.

## References and retained compatibility checks

The Langer input may be read in Frank de Zeeuw, *Spanned Lines and Langer's Inequality*, [arXiv:1802.08015](https://arxiv.org/abs/1802.08015), with the underlying inequality from Adrian Langer, *Logarithmic Orbifold Euler Numbers of Surfaces with Applications*, Proceedings of the London Mathematical Society 86 (2003), 358–396, DOI [10.1112/S0024611502013874](https://doi.org/10.1112/S0024611502013874). The real Melchior inequality is used in its standard point-line dual form. The exact Cuntz input is identified in Section 2.1.

The repaired historical 25-profile census remains available as a compatibility and independent cross-check: 37,850 five-degree vectors, all original 4,483 vectors retained. Its restored-Melchior residue check excludes every nonempty remaining B=67 branch. It is not needed to establish coverage in the complete 920-profile proof above. The old fixed-order B67/B68 searches are historical non-certifying artifacts and are not called by the supported proof runner.
