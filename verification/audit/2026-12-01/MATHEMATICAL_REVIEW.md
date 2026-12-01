# Fresh mathematical audit of erdos-506-circles

## Scope and overall conclusion

This review started from the project's pre-integration mathematical sources and the repaired n12 package. The removed external all-n formalization was not used to certify the independent arguments. Source inspection, new derivations and fresh executions were kept distinct: a successful run of a retained witness checker is not, by itself, proof that its input domain is complete.

The central new observation is that the direct restored-centre Melchior identity already used in the repaired n12 argument applies at every n. It gives much shorter independent proofs for n13, n14 and n15, and repairs the B54 n11 branches whose retained orbit/census evidence was incomplete. The n14 replacement is particularly important: it proves f(14)=73 without relying on the invalidated old classifier or an external all-n theorem.

No counterexample to any claimed numerical value was found. Several defects in the old evidence chain were found or independently confirmed. They must remain recorded even when a new proof bypasses them. The current independent proof routes still use named literature theorems and some trusted finite-search implementations; they are not a full Lean formalization of the geometry.

This report records the mathematical component of the audit. The separate finite-replay evidence logs document the actual large n8--n12 and n15/n16 executions; the separate n13 replay evidence documents the historical B80--B83 and local searches. Claims about those run results should cite those logs, not this report as a substitute.

## 1. Common geometric framework: checked

The admissible objects are finite sets of distinct real Euclidean points that are neither all collinear nor all concyclic. Only proper circles with at least three selected points are counted. The collinearity exclusion is essential: without it an all-collinear set makes the literal minimum zero.

A generalized-circle block is the full selected-point set on a line or proper circle with at least three selected points. Every triple belongs to exactly one block. Two distinct blocks meet in at most two selected points; two distinct line blocks meet in at most one. Consequently

    sum_s C(s,3)*b_s=C(n,3),     B=q+L.

Maximality is needed here and is consistently used in the inspected proof routes. Inversion at a selected pivot maps the other n-1 distinct points to a noncollinear configuration. If its image were collinear, the original set would lie on one generalized circle through the pivot. Adding the inversion centre back preserves noncollinearity.

The weighted incidence identity sum_p W_p=B is correct: a size-s block contributes 1/s at each of its s points. Removing radial terms counts proper circles instead. The radial contribution is at most (n-1)/6, since distinct radial lines use disjoint inverted points and 1/(j+1)<=j/6 for j>=2.

### Carrier bounds

For m selected points on a proper circle and r=n-m outside, the lower bound

    q>=1+r*C(m,2)-C(r+1,2)*floor(m/2)

is valid. Each outside point loses at most floor(m/2) carrier pairs to collinearity. For two outside points, their common resulting circles use disjoint carrier pairs: a shared carrier point would give three common points of two distinct circles. Pairwise truncated inclusion-exclusion gives the stated lower bound. The carrier itself contributes one.

For a line carrier, no pair is lost to collinearity with an outside point:

    q>=r*C(m,2)-C(r,2)*floor(m/2).

Its difference from the circle-carrier bound is r*floor(m/2)-1, nonnegative in every application here. All boundary tables used for n12--n15 were independently recalculated.

### Restored-centre identity

Let d_s(p) count size-s blocks through p and r_s(p) those that are original lines. The inverted Melchior slack is

    sigma_p=d3(p)-sum_{s>=5}(s-4)*d_s(p)-3>=0.

When the centre is restored, each rich radial line loses one Melchior unit and each ordinary radial direction creates one two-point line. Since those radial directions partition the n-1 other points,

    kappa_p=(n-1)+sigma_p-sum_{s>=3}s*r_s(p)>=0.

Writing K=sum sigma_p and ell_s for the original rich-line counts gives the exact global identity

    sum kappa_p=n*(n-1)+K-sum_{s>=3}s^2*ell_s.

Under q<=q0, it follows that

    U:=n*(n-1)+K-9*(B-q0)>=0.

This derivation uses neither a local candidate table nor an external formal endpoint. The restored configuration need not satisfy Langer's collinearity condition; only Melchior is applied to it. Langer is applied separately to the original n-1 inverted points with the explicitly established carrier cap.

## 2. External inputs and their exact roles

The principal inputs are literature theorems, not new axioms silently inferred from a finite table.

| Input | Exact use checked in this review |
|---|---|
| Real Melchior | Noncollinear finite real point sets, by projective duality; used before and after restoring the inversion centre. Equality is simpliciality. |
| Langer, in de Zeeuw's point-line form | For N points with no more than 2N/3 collinear: total line incidence at least N(N+3)/3. The integer ceiling is taken locally before summing. |
| Cuntz, eleven-line simplicial classification | In n12, maximum multiplicity five leaves only (7,8,4,0); the near-pencil is excluded. |
| Cuntz, twelve-line simplicial classification | In the new n13 proof, maximum multiplicity five leaves (8,10,3,1) and (9,7,6,0). The other table row has a sixfold vertex; the near-pencil has an elevenfold vertex. |
| Kelly--Moser and small orchard bounds | Retained n9/n10 and some finite reductions use their stated ordinary-line and exactly-three-point-line bounds. |
| Shnurnikov's pseudoline inequality | In the historical n13 local domain, it excludes (15,1,3,3). The twelve-line dual arrangement has maximum multiplicity five, so the hypothesis of no more than n-3 concurrent lines is satisfied. This input is not needed in the new short n13 proof. |
| Generic eleven-line rooted search | The new n11 seven-five-block terminal uses only the two excluded rows (4,15,1,0) and (7,10,3,0). This does not assume f(12). |

The primary sources checked include:

* Frank de Zeeuw, *Spanned Lines and Langer's Inequality*, [arXiv:1802.08015](https://arxiv.org/pdf/1802.08015), Theorem 1.1 and the displayed Melchior inequality.
* Michael Cuntz, *Simplicial Arrangements with up to 27 Lines*, [arXiv:1108.3000](https://arxiv.org/pdf/1108.3000), Theorem 1.1 and the Section 5 table, printed page 15. The eleven-line row is (7,8,4); the twelve-line rows are (6,15,0,0,1), (8,10,3,1), (9,7,6).
* Burr, Grünbaum and Sloane, *The Orchard Problem*, [author-hosted paper](https://neilsloane.com/doc/Me34.pdf), Table I and Theorem 5. The definition counts lines containing exactly three points; t3(8)=7 and t3(9)=10 are the correct inputs for the inspected n9/n10 reductions.
* I. N. Shnurnikov, *A t_k Inequality for Arrangements of Pseudolines*, [published article](https://link.springer.com/article/10.1007/s00454-015-9744-4), Discrete & Computational Geometry 55 (2016), 284--295; the author's [arXiv:1203.1296](https://arxiv.org/pdf/1203.1296), Section 3, equation (3), gives the same inequality. It states `2*t2+3*t3>=16+sum_{r>=4}(4*r-15)*t_r` when `t_n=t_(n-1)=t_(n-2)=0`. The historical row (15,1,3,3) would require 33>=34.

Cuntz's completeness and the geometric theorems underlying Langer are used as published inputs. This audit did not independently reproduce those outside research projects. Shnurnikov is needed in parts of the historical finite chain, but not in the new n13/n14/n15 proofs or the new n11 B54 replacements.

## 3. Results by range

### n8 and n9

The n8 leave/Fano/parity argument was reviewed independently. The SQS/Fano reduction, the four-triple tetrahedron leave, the eight-triple leave split, and the final rich-line incidence contradictions are consistent. The eight-point construction and its exact block counts are checked by the finite replay.

For n9, the exceptional two-carrier packet obstruction is valid in both geometric cases. On intersecting lines, signed chord products give the stated forced collisions; on parallel lines, equality of endpoint sums gives an immediate collision. A purported 2+2 generalized circle cannot be a line in those configurations, since two points on one carrier already determine that carrier line. The local ordinary-line and orchard inputs are appropriate. The exact finite-cover replay is separate evidence for complete branch coverage.

### n10

The carrier reductions for maxima 9,8,7 and the six-line case are correct. The maximum-four parity argument correctly uses even residual triple multiplicity at every pair. The 6+4 classification has a mathematically appropriate exact-cover domain; its determinant/rank arguments exclude the surviving metric packets in intersecting, tangent and disjoint carrier normal forms.

The complementary 5+5 route likewise relies on exact finite enumeration and rank/torsion certificates, followed by the common-pole metric terminals. Intersecting or tangent carrier cases collapse by the rank-nine equations; the noncollision angular cases occur in the disjoint/concentric normal form. The max-five-line route uses explicit power identities and fresh finite packet generation.

The non-complementary max-five-circle branches require both valid geometric clauses and a complete finite case split. The new [metric-cut note](../../independent/replay/N10_METRIC_CUTS.md) supplies explicit derivations for the first three canonical packet exclusions. These were independently checked against the actual `intersect_base`, `triple_base` and `four_base` labels in the canonical CNF generator:

* Inverting the common point of two five-point carriers turns three cross-circle power identities into a common signed ratio of +1 or -1. Three distinct parallel joining lines would then have to pass through the same finite point.
* Inverting the common point of three five-point carriers gives a triangle and three collinear side points. The three power identities imply `xyz=(1-x)*(1-y)*(1-z)`; their collinearity determinant implies the negative equality. All factors are nonzero, so this is impossible over the reals.
* For the four-carrier packet with lines 0478 and 1356, the parallel-line chord sums force a collision. For intersecting lines, chord products force three distinct coordinates to take only the two values +1 and -1. The first two proper carriers already suffice.

The fourth packet's retained antipodal radical-axis argument was also checked, including its distinct-circle and nonzero-power conditions. Its two final supports must be proper circles, as the actual generator requires. Thus none of these arguments silently replaces a general `G` label by an unjustified proper-circle assumption.

The separate [case-coverage note](../../independent/replay/N10_CASE_COVERAGE.md) explains the canonical schedules. The triple and line-pair bounds give `25-3*k<=h<=floor((106-10*k)/4)` and the six tight `(ell4,L)` cells. In the thirteen-triple-line cell, pair budgets initially also allow three rows with ten AAB lines. Those ten lines would cover every carrier chord and leave a perfect matching of ordinary AB pairs, forcing zero ABB lines and three BBB lines. Three pairwise linear triples cannot fit on five outside points. This excludes the omitted rows in the AB branch as well as the AA branch. The remaining nine line-type rows, four three-edge graph orbits and two two-edge graph orbits cover the listed subcases; a separate BB sweep is unnecessary by the proved ordinary-pair lemma.

**Checker correction and completed replacement:** the initial C LRAT checker falsely accepted invalid proofs, so its old success messages remain superseded. Following the local execution interruption, the [fresh n10 CI replay](n10-cake-ci/46702530753-1/REPORT.md) regenerated and checked all 122 canonical CNFs with native UNSAT, two DRAT stages and exact CakeML acceptance. See [the defect and replacement protocol](LRAT_CHECKER_CORRECTION.md).

The historical WASM solver's UNSAT status alone was not an independently checked proof certificate. The new native replay regenerates the same canonical CNFs and requires both DRAT-trim and a separate LRAT checker to validate each completed case. **The completed independent aggregate now covers exactly 61 AA and 61 AB cases.** No geometric error was found in the reviewed reductions or new metric-cut derivations. Certificate validation concerns the generated CNFs; the geometric reduction and completeness arguments remain separate mathematical obligations, not Lean kernel theorems.

### n11: old coverage gaps and independent repairs

Two old proof-evidence problems were confirmed. The M6 file `exact_orbit_block_line.cpp` stops at the first successful four-block/line completion. Its SAT result does not establish that every completion has the specific coordinate pattern used in the old note. The original M7 note states universal census counts, but the active package did not contain a producer for those counts. Merely rerunning the phase script, which refers the reader to those notes, did not reproduce them.

These issues are now bypassed by the new independent B54 arguments:

* For k=b5 in {4,5,6}, the restored budget and two six-value residue inequalities exclude the profiles. The k=6 equality case is contradicted by block-intersection parity. No stored orbit data or Cuntz input is needed.
* For k=7, the same budget leaves two relevant cases. Two general eleven-line exclusions eliminate them. The dedicated verifier freshly compiled the generic solver and checked all 50 root jobs: 16 for (4,15,1,0), 34 for (7,10,3,0). It used no retained NO summary or n11 orbit list.
* The fresh census independently regenerated the M3 precursor: fifteen Venn types with the three blocks labelled give exactly seven block-permutation orbits. Its elementary description is by pair intersections a,b,c<=2 and triple intersection t, with union condition a+b+c-t>=4; the seven sorted types are 022/0, 112/0, 122/1, 222/2, 122/0, 222/1, 222/0. They match the retained terminal inputs.

The M7 solver source was checked for mathematical generality. It receives only wire count, root parallel-group order and remaining event counts. Every admissible root multiplicity partition and cyclic group order modulo reflection/rotation is enumerated. Internal labels are free because only multiplicities are prescribed. The DFS explores every adjacent increasing-block reversal; its subset-sum pruning is necessary, and its memoization/symmetry preserve future reachability. The heuristic changes move order only.

This closes the identified n11 support/census gaps through replacement arguments and a fresh precursor reconstruction. It does not make the old first-SAT witness argument universally valid after the fact. The other n11 profile layers retain their separately replayed finite/projective proofs.

### n12

The complete repaired-domain argument has a coherent mathematical dependency chain:

    920 raw profiles -> 42 local-composition survivors -> 13 restored-budget
    survivors -> 2 tagged survivors -> 2 complete finite terminals.

The raw-domain bounds are correct: maximum block size six, B<=70, b6<=4. The local inversion has eleven points and at most five collinear, so Langer's integer incidence minimum is 52. The Cuntz equality row (7,8,4,0) must be retained and is retained. The 155 arithmetic rows are reduced by the 23 rooted exclusions plus four elementary projective exclusions, with one overlap already removed by the equality classification, to 129 rows.

The four projective exclusions were reviewed: the finite-set translation argument; the six-triple residual graph with its four symmetry types and a^2-a+1 obstruction; the 3-by-3 connector-grid affine automorphism argument; and the two-extra-lines contradiction. No new mathematical error was found in those reductions.

The tagged DP's omitted aggregate coordinates follow from the pair, sigma and restored-centre identities; it does not lose an independent equality. The B65 line-layer conclusion is now inconsistent with the tagged requirement of triple-only rich lines. The B66 terminal requires sixteen rich lines and the generated completions have line clique at most fifteen. The fresh finite execution supplies the actual search evidence; the domain proof does not depend on a historical B>=63 claim or a fixed-label initial wire order.

This remains the most substantial finite-computation part of the current independent route. The geometry-to-enumeration correspondence and classifier completeness are mathematical arguments reviewed here, not Lean theorems.

### n13: new short proof

The new argument requires only the carrier bound, Melchior, Langer and the stated twelve-line Cuntz equality data. It does not require the 214-row table, the 41 historical local exclusions, or any B80--B83 engine.

Under q<=60, maximum block size is six and b6<=4. The local combined slack is a positive multiple of three; Cuntz supplies the positive value in the sigma=0 case. Consequently K+A>=39. The restored budget and triple identity then leave only

    (b3,b4,b5,b6)=(36,35,3,4) or (38,32,4,4),

with K=6 or 7. Four six-blocks force at least ten points of six-degree at least two. Cuntz's sigma=0 rows have six-degree at most one, so K>=10, a contradiction. The proof is algebraic; the independent raw census of 1,411 profiles is an additional check, not a completeness prerequisite.

The old inherited B<=79 evidence was not falsely relabelled as freshly rerun: one retained B78 program only finds four feasible profiles. The new proof replaces that inherited dependency. Historical B80--B83 runs are valuable separate regression checks, but are not inputs to this new proof.

The fresh historical replay now completes all **49,595 B81 five-block systems**: 384 for k=9, 35,326 for k=10, 13,418 for k=11, 295 for k=12 and 172 for k=13. The k=7 and k=8 degree cases are excluded by their pair-intersection slack. The four-block terminals and the k=13 line-21 test were executed freshly; these are not merely accepted cached case JSON files.

An additional independent aggregate DP checked all nonnegative profiles with triple count 286, b6<=4 and B=81 or B=82, conditional only on the supplied 214-row local domain. It started from 36 and 40 raw profiles and found exactly the seven B81 profiles and eleven B82 profiles used by the terminal engines. The historical local-domain accounting is 264 elementary arithmetic rows, minus eight Cuntz exclusions, minus the one Shnurnikov exclusion described above, minus 41 freshly replayed rooted exclusions, leaving 214. This validates the stated historical profile coverage separately from the new proof, which uses none of that table.

### n14 and n15: new direct dual certificates

The n14 historical sigma=1 classifier's doubled initial root-crossing budget invalidated its negative outputs. A positive pseudoline witness disproves the claimed pseudoline exclusion; it is not a straight-line realization or a counterexample to f(14)=73. The old quota-root coverage issue is separate. Both defects remain in the error record.

The independent n14 replacement assumes q<=72, excludes carrier sizes at least eight, uses the local Langer integer threshold 70, and derives

    20*K+15*A+28*U+12*b5+18*b6=-28.

All terms on the left are nonnegative. This proves the lower bound without the old classifier or an external all-n theorem.

For n15, q<=84 likewise leaves block size at most seven. The local integer threshold is 80. The exact identity is

    10*K+20*A+30*U+23*b3+2*b4+10*b6+25*b7=-5.

Again all terms are nonnegative. No orbit census, Cuntz classification or finite search is required in this new proof. The older n15 computations have also been freshly replayed and their missing D0 five-family census independently reconstructed, but these are no longer necessary for the lower bound.

### n16 and the uniform range

The n16 proof's weighted-inversion, rich-line and seven-circle arguments are consistent. The m7-circle case would force at least six seven-circles; their incidence moment on sixteen points exceeds the pair-intersection capacity. The m8-circle dual has the required pointwise coefficients on all allowed carrier compositions. Larger carriers are excluded by the elementary bound.

For the uniform range, the weighted Langer--Melchior certificate has the exact coefficient slack

    (R-j)*(j-3)*(j-2)/(12*(R+1)*(j+1))>=0.

The resulting bound, the radial correction and the large-carrier split are valid. The integer boundary values n17 and n18 were checked separately; the n>=19 polynomial comparison is positive on the required range. No new gap was found in the uniform proof.

The main independent manuscript starts at n8. This audit must not be described as an independent geometric proof of the small n4--n7 values merely because the removed all-n project had covered them.

## 4. Standalone Lean: what is and is not established

The current `verification/independent/RestoredCentreArithmetic.lean` was read independently. Its nine reviewed theorem statements match the written arithmetic consequences. It imports the Lean distribution's Omega tactic, not Mathlib or the removed external development.

The n13 theorem explicitly assumes the combined-slack inequality and the implication from four six-blocks to K>=10. The separate histogram theorem proves the count of high-degree points, but the geometric/Cuntz bridge to the slack implication is outside Lean. The n14/n15 theorems assume the exact triple identity and nonnegativity of the three stated slacks. The n11 theorems prove residue lower bounds and the equality histogram under explicit incidence and pair-moment hypotheses.

Accordingly, these are kernel-checked integer consequences. They do not themselves define arbitrary point configurations, count all Euclidean circles, prove inversion, Melchior, Langer or Cuntz, or verify the general sweep theorem and C++ search. The file's header states this boundary accurately. The independent arguments in this repository have not been fully formalized in Lean.

The pre-existing `verification/lean/` wrappers remain an optional comparison with Wrona's separately authored, pinned external all-n development. Its previously checked Euclidean endpoints and axiom reports concern that distinct formal proof. Removing its recently vendored source does not invalidate those historical checks, and retaining the comparison does not make the external theorem an input to the new n11/n13/n14/n15 arguments. A fresh replay of the external development has its own execution record; it must not be conflated with either the nine small arithmetic theorems or the finite-search replay.

## 5. Remaining limitations and publication language

No unresolved mathematical gap was identified in the combined newly reviewed routes after the n11 repairs above, subject to the explicit external theorems and finite-search completeness arguments. This is a bounded audit conclusion, not a numerical probability of correctness or a guarantee that every historical file is valid.

The following distinctions should remain visible in the repository and manuscript:

1. The old n14 proof is withdrawn. A new proof of the same value does not validate the old negative search.
2. The old n11 M6 first-SAT program and missing M7 producer do not certify universal geometric coverage. The new residue proofs supply the replacement.
3. The aggregate historical n13 verifier did not freshly regenerate every count. In particular the former B81 sentence claiming that this aggregate regenerated all counts was an overstatement. The separate fresh replay now checks all 49,595 B81 systems. Its full-engine logs and the new short proof have different roles.
4. A fresh execution verifies the behavior of the retained program on its stated domain. Completeness of that domain is a separate theorem that must be explained, as in the repaired n12 and new n11/n13 arguments.
5. The fresh audit reproduced fail-open behavior in old n15 residue readers on missing input. Separate strict overrides now reject missing/malformed inputs and positive survivors, with negative controls and fresh genuine inputs checked. Their search logic was compared with the frozen originals; the new mathematical proof does not silently repair the historical software.
6. Literature classification inputs are still inputs. The small independent Lean file proves arithmetic after the stated reductions, not the whole original geometry problem.
7. The new short proofs have been checked independently within this audit and by exact arithmetic. They have not thereby become externally refereed publications. Keep the versioned error record, source pins and fresh evidence.

The checked current manuscript and supplement agree with the new proof routes and distinguish the frozen release from later audit additions. The carrier wording correctly says that every block has size **at most** seven. The manuscript titles, repository name and earlier source paths remain unchanged. The removed full formalization and retained optional external wrappers are described as separate from the independent arguments. The complete n10 certified sweep and its independent final aggregate subsequently passed all 122 canonical cases; the [final inventory](RESULTS.json) records that result. The [repository-wide follow-up](full-recheck/README.md) also added and successfully replayed the n8 leave census, n11 B49--B54 profile domain and B51 membership linkage. Those prerequisites were not established by the earlier 42-stage driver alone.

## Audit artifacts supplied for integration

The public `verification/independent/` directory contains the proof notes and dependency-free arithmetic verifiers for n13, n14, n15, the n11 B54 k=4/5/6 residues, and the n11 k=7 terminal. The k=7 verifier additionally compiles the corrected generic rooted solver and replays both general row exclusions. All these new verifiers completed successfully in this audit. The metric-cut note, canonical-case coverage note and certified-replay tools document the additional n10 obligations. Their actual execution coverage belongs in the accompanying evidence inventory; availability of a replay script is not a claim that its full run has finished.
