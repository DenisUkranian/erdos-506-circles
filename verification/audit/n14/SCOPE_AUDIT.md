# Focused audit of initial-order assumptions outside n=12

Date: 2026-11-30. Scope: the released v1.0.2 archive, its active n=13
B80/B81/B82/B83 entry points, and the active n=14/n=15 proof runners.
This is a focused source audit of the M2 failure class, not a new exhaustive
verification of every algorithm or of all of their mathematical inputs.
This note describes the frozen predecessor. The subsequent correction and retirement of its affected entry points are documented in `../../../ERRATA.md`.

## Findings and their exact status

| Item | Status established by this audit |
|---|---|
| n=13 B80/B81/B82 fixed block-system searches | No occurrence of the n=12 M2 design found in the active sources inspected. Their fixed labelled systems are tested by block packing and clique searches, not by a single-order allowable-sequence decision. |
| n=13 local classification and B83 rooted searches | Root-size cyclic orders are explicitly enumerated. The B83 hypergraph enumerator generates unknown incidences from six equal root groups. No occurrence of M2 found. |
| n=14 `sigma1/root_local12.cpp` | **Confirmed invalid search model:** root crossings are counted twice. Every one of the 86 published jobs is forced to return NO for an inversion-budget reason unrelated to its geometric feasibility. |
| n=14 claim that every local defect differs from one | **Unsupported by the released 86-job certificate.** This audit does not assert that the mathematical claim is false. A real geometric defect-one example would be needed to establish its falsity; an allowable-sequence example would refute only the corresponding pseudoline NO claim. |
| n=14 top-level root/quota searches | **Uncovered initial-order dependence:** some root-size orders, and ordered assignments of local quotas to root groups, are replaced by unordered normal forms without a supplied completeness argument. The identified wrappers do not enumerate the missing orders. No positive witness for these separate top-level quota scans has yet been used to decide whether their final NO claims happen to remain true. |
| n=14 `(10,27,0)` Pappus/Desargues terminal | Its four-orbit shortcut alone has the same order-normalization concern. The active extended runner additionally tests all 286 labelled quota placements, so that specific concern is covered on the extended path. |
| n=15 active phases | No occurrence of the M2 design found in the five active phase dispatchers and their block/clique engines. This part was independently source-audited by the computational auditor. |
| Formula `f(14)=73` | **Not disproved by these findings.** Certification through an independently compiled Lean endpoint is a separate proof route; it must not be described as repairing these archived search certificates. |

The previous n=12 repair is unaffected: its new complete-domain proof uses
the restored-centre Melchior inequality, exact aggregate enumeration, and
the freshly rerun B65/B66 terminals. It does not use the n=14 files discussed
here.

## Locations and active entry points

In this note, `BASE` denotes

```
computation506/nested/base/
  Erdos506_MASTER_BY_N_2026-08-20_v57_RECOVERY_CHECKPOINT
```

and `N14` denotes `BASE/n=14/01_COMPLETE_WORKING_PACKAGE`.
`B80`, ..., `B83` denote the corresponding extracted archives under
`computation506/nested/`.

The outer archive's `proof506/Erdos506/verify.py:90` calls
`N14/run_extended_final_n14.sh`; line 91 calls the n=15
`run_independent_proof.sh`; lines 95–98 select the four n=13 runners.
Thus the sigma-one and quota paths below are active proof dependencies,
not merely abandoned exploratory files.

## 1. Confirmed n=14 root-event double counting

### 1.1 Exact source and invariant

Let `t_k` be the number of k-fold vertices of the original 13-line
arrangement. Let `a_k` count its k-fold vertices on a selected root line.
After the root line is sent to infinity and removed, the remaining 12 wires
have root-parallel groups of size `k-1`, occurring `a_k` times.

The start permutation used by the released engine has every such group
already reversed. Consequently it has

```
I0 = sum_{k=2}^6 a_k * binom(k-1,2)
```

inversions. The finite events still to be performed have counts
`r_k=t_k-a_k`. The correct pair budget is

```
I0 + sum_{k=2}^6 binom(k,2) * r_k = binom(12,2) = 66.
```

`N14/sigma1/root_local12.cpp` instead does all of the following:

1. Line 17 forms `c=t-a` **and adds** `a_k` to `c_{k-1}` for `k=3,...,6`.
2. Line 18 verifies that the resulting event pair budget is 66.
3. Line 19 starts with every root group already reversed.
4. Lines 12–14 allow only reversal of an adjacent increasing block.
5. Line 10 requires the final complete reverse permutation after all events.

Reversing an adjacent increasing block of length `k` increases the inversion
number by exactly `binom(k,2)`: only the mutual order of pairs inside that
block changes. It never removes any inversion. A successful search with
the released counts would therefore have to end with `I0+66` inversions.
The target permutation has exactly 66. For every tested job `I0>0`, so
success is arithmetically impossible before any geometric restriction is
considered.

The added terms are appropriate when counting *all* intersections of the
deleted-line arrangement, including the points that were on the deleted
root. They are not the remaining finite-event counts of a search whose
initial state has already performed those root crossings. Either model can
be described consistently; the released engine combines both.

### 1.2 All 86 active jobs

`repair506/math/n14_root_model_audit.py` independently reads the frozen
`sigma1/sigma1_jobs.txt` and verifies the invariant for every job. Its output
is `n14_root_model_audit.json`. Results:

- 86 jobs, all with released remaining pair budget 66;
- initial inversion counts range from 6 to 19;
- correct finite-event pair budgets are `66-I0`;
- 394 distinct root-size cases occur after quotienting by cyclic rotation
  and reversal, rather than the 86 sorted starts in the released file.

The first job has

```
t=(6,20,2,0,0), a=(3,3,1,0,0), groups=(3,2,2,2,1,1,1).
I0=6.
Correct r=(3,17,1,0,0), pair budget 60.
Released c=(6,18,1,0,0), pair budget 66.
```

The released search thus asks for 72 inversions in a permutation with
at most 66. The independent computational auditor obtained the same
all-86 conclusion in `evidence/n14-sigma1-double-count-audit.json`.

No fresh exhaustive search is necessary to establish this defect.
Rerunning the old program faithfully reproduces its erroneous model.

A subsequent corrected search produced an independently verified positive
allowable sequence for active job 26:

```
t=(11,9,5,1,0), a=(4,2,0,1,0),
groups=(1,1,2,1,2,1,4), initial inversions=8, finite pair budget=58.
```

It uses 19 moves and appears at the seventh of nine cyclic root-size orders
(the first six searched orders were NO). The computational auditor checked
the full wiring trace and all 78 pairs of the resulting 13 projective
pseudolines independently. See
[`sigma1_positive/positive_trace.json`](sigma1_positive/positive_trace.json),
[`sigma1_positive/verified_trace.json`](sigma1_positive/verified_trace.json), and
[`sigma1_positive/verify_positive_trace.py`](sigma1_positive/verify_positive_trace.py). This refutes
the released universal **pseudoline** NO claim for these parameters. It does
not establish real straight-line stretchability, and therefore does not
disprove the real local sigma-one exclusion or the circle-count formula.

### 1.3 An explicit real example showing general-model unsoundness

The same arithmetic problem is not a benign rejection that every real
arrangement would satisfy. Consider the 13 real points

```
(i,i^2), i=1,...,12; and (3/2,5/2).
```

The last point lies on the chord joining `(1,1)` and `(2,4)`. It lies on no
other chord: a chord through parabola parameters `i,j` has equation
`y=(i+j)x-ij`, so passing through the new point is equivalent to
`(2i-3)(2j-3)=-1`, which forces `{i,j}={1,2}` for these integer parameters.
No three original parabola points are collinear. Thus the dual real
13-line arrangement has exactly `t=(75,1,0,0,0)`.

Choose a root among the three lines through its unique triple point. Its
root type is `a=(10,1,0,0,0)`. The correct model starts with one inversion
and has 65 remaining double events. The released model starts with the
same one inversion and demands 66 double events, so it cannot accept this
real arrangement. The accompanying Python audit verifies the point-line
incidences with exact rational arithmetic.

This example is **not** one of the sigma-one configurations and is **not**
a counterexample to the Erdős circle-count formula. Its purpose is solely
to make the general search-model error concrete.

## 2. Where the invalid certificate enters the n=14 proof

### 2.1 Entry and claimed lemma

- `run_fast_final_n14.sh:16` invokes
  `sigma1/verify_sigma1_coverage_and_logs.py`.
- The latter's lines 44–56 compare the 86 saved NO logs to the enumerated
  root types; line 60 prints that local Melchior defect one is impossible.
  It checks replay/coverage data, not the inversion-budget semantics.
- `run_extended_final_n14.sh:7–16` recompiles the faulty source and reruns
  all 86 sorted-start searches. Fresh execution cannot correct the model.
- `proof/N14_PROOF_CHAIN.md:64–70` uses these outputs to infer `sigma!=1`.

This establishes an invalid proof certificate and leaves that local lemma
unproved by this route. It does not establish its mathematical negation.

### 2.2 Downstream consumers

The following active files exclude defect-one local rows explicitly:

| Active source | Relevant code location | Role |
|---|---|---|
| `lower_B/verify_B9596_farkas.py` | 26–31, especially 29 | Deletes `sig==1` before checking the exact rational Farkas inequalities for B95/B96. |
| `lower_B/verify_B96_support_reduction.py` | 17 | Deletes `sig==1` in the support reduction's local menu. |
| `lower_B/b96_support9_scan_fast.cpp` | 7 | Deletes `sig==1` before the support-nine local degree tests. Called by the extended runner at 19–21. |
| `final_13260/verify_13260_farkas19.py` | 41 | Deletes `mel==1` in the final-layer Farkas menu. |
| `final_13260/verify_13260_anchor_duals.py` | 33 | Deletes `sig==1` in the anchor menu. |
| `final_13260/verify_13260_profile_3421125_integrality.cpp` | 13 | Explicitly cites the purported exact `sigma!=1` lemma. |
| `final_13260/verify_13260_Cfamily_z8.cpp` | 5 | Deletes `s==1` in the residual menu. |

The fast runner invokes the B95/B96 stages at lines 19–27 and the final
layer at lines 59–65. Consequently the complete n=14 computational proof
cannot be recovered merely by ignoring the faulty sigma-one executable.
The omitted local types must be excluded by a sound replacement proof, or
restored in every dependent calculation with renewed verification.

There are useful limits to this dependency statement:

- `lower_B/verify_local_674_over35.py:12–15` **does not** remove sigma-one
  rows. Its weighted universal inequality and the resulting lower bound
  `B>=95` are not invalidated by this particular finding.
- The B97 files sometimes handle sigma-one rows within their own
  profile-specific arguments. For example,
  `inherited_v36/new_move/verify_erdos506_n14_B97_b6three_complete_arithmetic.py:30–50`
  explicitly enumerates them and derives an additional necessary bound.
  This audit does not assert that every B97 terminal depends on the faulty
  global sigma-one exclusion.
- No arithmetic or geometric counterexample to `f(14)=73` was produced.

## 3. Separate n=14 initial-order coverage gaps

### 3.1 Root-size orders

`top_level/root_generic13.cpp:23–24` constructs a single sorted list of root
groups: all groups of size 3, then size 2, then size 1. Its remaining counts
at line 25 are the correct `t-a`; it does **not** repeat the double-counting
error. Its callers nevertheless use one sorted start to assert a universal
NO for root types with multiple cyclic size orders.

| Root `(a2,a3,a4)` | Number of cyclic/reversal size orders | Active use |
|---|---:|---|
| `(4,3,1)` | 19 | `verify_10251_complete.py:10`; `verify_7242_complete.py:12` |
| `(2,4,1)` | 9 | `verify_7242_complete.py:13`; the other top-level wrapper records YES for its tested start |
| `(1,3,2)` | 6 | `verify_7242_complete.py:10` |
| `(0,5,1)` | 1 | Unique size pattern, but assigned quotas still require ordered coverage |
| `(1,6,0)` | 1 | Six equal pairs and one singleton; no size-order gap of this kind |

These counts are checked by `n14_root_model_audit.py`. Moving the root to
infinity and changing the affine cut can rotate or reverse the cyclic
order of its intersection groups. Arbitrary permutations of different
groups are not justified by that operation. The cited sources neither
enumerate the additional orders nor prove that their feasibility is
independent of this order.

### 3.2 Quota assignments to ordered wires

`top_level/scan_10251_quota.py:19–28` generates *unordered* multisets of
unordered pairs of quota types. Lines 36–58 sort the coquadruple types,
root pairs and singletons; lines 60–70 flatten one canonical representative
to the ordered target array. Lines 80–84 pass that array and one fixed group
order to `root_quota13`.

Likewise, `top_level/scan_7242_last3.py:7–25` sorts each pair and the list of
pairs, then assigns the quotas in that order to the fixed start
`3,2,2,2,2,2` at line 26.

The quota engines attach their per-line bounds to these wire labels:
`root_quota13.cpp:11–16,19–20` and
`root_quota13_4.cpp:11–16,18`. A permutation of root groups, or a swap of two
different quota types within one root group, changes the relative position
of the labelled quotas in the initial wiring order. It is not a symmetry
of that fixed-order problem merely because it is a symmetry of the
unordered root-incidence partition. No all-ordered-placement cross-check
was found for these two scans. Their active callers are
`verify_10251_complete.py:14–18` and `verify_7242_complete.py:16–18`, selected
by `run_fast_final_n14.sh:50–51`.

This is a structural coverage gap, independently of the already reported
fail-open handling of process failures in the quota scans. Making a
wrapper fail closed does not repair missing mathematical cases.

### 3.3 A similar shortcut with an active coverage remedy

The `(10,27,0)` Pappus/Desargues engine starts with six reversed pairs and
one singleton. The four-orbit version
`inherited_v36/new_move/verify_erdos506_n14_102700_PD_four_orbits.cpp:34`
uses four quota placements modulo arbitrary pair permutations and flips.
The orbit-count script verifies an unordered partition classification; by
itself that does not establish equivalence of the fixed-order DFS runs.

However, the extended runner's lines 26–29 invoke
`verify_erdos506_n14_102700_PD_all_labelled.cpp` through
`crosscheck_erdos506_n14_102700_all_286.py:4–14`. That cross-check enumerates
every three-subset of the 13 ordered wire positions, so all 286 quota
assignments are covered directly. Six equal pairs plus one singleton have
only one cyclic size pattern. The dynamic triple incidences are generated
inside the DFS, not fixed before it. Accordingly this specific extended
terminal is not identified as an M2 failure by the present audit.

### 3.4 Other n=14 engines inspected

The three small orchard calls use only equal pair groups and at most one
singleton; the 13-line orchard engine uses six equal pairs. Their remaining
counts are finite-event counts. The `(7,26,1)` C-root and `(7,28,0)` calls
use root type `(1,6,0)`, also a single cyclic size pattern.

The B95/B96 block-support engines and active B97 clique engines do not
perform labelled allowable-sequence tests. In particular,
`verify_erdos506_n14_B97_191730_slack17.cpp:18–29,31–40` is a compatibility
clique enumeration; the output name `allowable5` means admissible five-block
supports, not a wiring-order realizability test.

The inspected final `(13,26,0)` production path similarly uses block-support,
Farkas, degree, and clique constraints. Several older files containing
`PD_fixed`, `PD_history_enumerator`, or `line_type_quotas` occur in the
archive but are not invoked by the current final-layer dispatcher. They
are not used to excuse or enlarge the active-path conclusions above.

## 4. n=13 B80/B81/B82/B83

### 4.1 Fixed labelled block systems are tested without wire orders

The B80 v76 runner calls `verify_inherited_terminals.py` and
`verify_symmetry_and_coverage.py`. The former selects the inherited
`verify_n13_B80_two6_exact.cpp` and the k12 Cuntz terminal; the latter checks
coverage of the fresh exact block searches. The two-six source uses exact
compatibility clique enumeration (`has_target_clique`, lines 42–70;
`has_allowed_degree_clique`, lines 101–155), not an allowable-sequence
acceptance test for the fixed labels.

B81's live lower engines and the source files extracted from its k11/k12/k13
dependency archives were inspected. The important fixed-five routine
`lower/verify_B81_fixed_five_line21_dynamic.cpp:15,21–23` tests whether enough
pairwise line-compatible residual blocks can coexist. Its `CT` object is a
clique solver. No initial wire order or numeric-increasing reversal is part
of that test. The `hfirst5_enumerate.cpp` permutations canonize block
supports; they are not followed by a fixed-order matroid test.

B82's mixed `verify_profile_large_exact.cpp:15–18` is likewise a block
packing/clique solver. Its pure k14 terminal
`pure/k14_v72/verify_B82_k14_four_line22.cpp:18–32,52–69` checks possible
rich-line layers through compatibility cliques. Fixed labelled five-block
families do not subsequently pass through an M2-style allowable checker.

This source audit therefore found no analogous fixed-incidence/single-order
step in those active B80/B81/B82 paths. Their many other proof conditions,
data completeness claims and implementations are not all recertified by
this narrow conclusion.

### 4.2 The shared local classification enumerates cyclic root orders

The v63 local-classification dependency appears in B80/B81/B82. Its source
was extracted read-only to `repair506/math/scope_sources/` for inspection.

- `run_root_classification.py:11–21` enumerates all multiset orders and
  quotients only by rotations/reversal.
- Lines 22–36 enumerate root types, use the finite counts `t-a`, and submit
  every cyclic representative to `root_allowable`.
- `verify_root_classification.py:13–24,45–61` independently reconstructs the
  same cyclic coverage when checking the recorded outputs.
- `root_allowable.cpp:66–71` counts the initial inversions and checks that
  their sum with the remaining event pair budget is the required total.

Thus the two n=14 root-model problems are absent in this inspected local
classifier: it does not discard cyclic root-size orders, and it does not
count root events twice.

### 4.3 B83

`B83/classify_global_line_types.py:5–16,17–29` explicitly enumerates cyclic
root-size representatives and submits finite counts `t-a`. Its
`root_allowable.cpp:66–71` checks the combined initial/remaining pair budget.
The DFS generates the remaining incidence relation rather than checking a
previously fixed labelled relation.

`B83/enumerate_23T_hypergraphs.cpp` begins with six reversed pairs and then
enumerates 9 double and 17 triple events, producing the labelled triple
families as output. The six root groups all have size two. There is no
pre-existing labelled hypergraph being tested at only one order; any
unlabelled realization may be labelled in its starting order. Its later
isomorphism and algebraic-obstruction checks operate on the generated
families. This is distinct from n=12 M2, where the labelled family was fixed
before the start permutation was chosen.

No n=13 M2 occurrence was established by this focused pass.

## 5. n=15

The computational auditor followed all five active phase scripts and their
nested shell dispatchers. The invoked C++ and Python sources have no
wire-reversal, `Allow::fire`, or fixed-initial-order allowable routine.
The actual line terminals are clique searches, including:

- `verify_h6_D0_t17_terminal.cpp:25–68`;
- `verify_h6_D0_all_five_orbit_terminals.cpp:31–40`;
- `search_h4_combined45_exact.cpp:18–51` for exact block selection.

Permutations in the support enumerators range over the relevant S6/S7
canonical-support actions. The identifier `allow5` denotes admissible
five-block supports. No occurrence of the n=12 M2 class was found on this
active path. This is a source-scope result, not an independent proof of the
entire n=15 computation.

## 6. Consequence for publication and replacement proof routes

The released n=14 computation should not currently be labelled a complete
independent computational proof. Correcting the 86-job event budget is
necessary but not sufficient: those jobs also need cyclic-order coverage,
and the separate top-level root/quota coverage gaps must be resolved or
removed from the certifying path. Positive corrected pseudoline outputs,
if found, would require a further real-realizability argument or a different
proof, not reinterpretation as NO.

An independent Lean theorem for arbitrary real 14-point configurations can
instead certify the required lower bound if its theorem statement,
geometric counting bridge, complete import closure and axioms are checked.
The Lean auditor identified the independent selected-six-block route in
`V1/LangerApplicationFiniteWindowFinal.lean`, with the circle and line
endpoints in `LangerApplicationFourteenSixCircleFinish.lean` and
`LangerApplicationFourteenSixLineEndpoint.lean`. This audit records that
route as a separate replacement candidate; its final compilation and axiom
report belong to the formal verification audit. It does not rehabilitate
the old sigma-one logs or establish the excluded local lemma by itself.

The correct public distinction is therefore: invalid archived certificates;
specific local claims left unsupported by those certificates; a repaired
complete n=12 computation; and, separately, any fully checked formal n=14
theorem used as an alternative proof.
