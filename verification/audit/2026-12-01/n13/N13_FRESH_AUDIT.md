# Independent n=13 source replay — 1 December 2026

## Outcome and scope

The B80–B83 computations and the 41-row local classifier were rerun from
authenticated source, with newly generated degree vectors and block families.
All completed terminal domains passed. No surviving configuration was found.
The imported full Lean development was not used as evidence for these runs.

This is a computational and source audit, not a Lean proof of the search
algorithms or their geometric reductions. The separately reviewed
restored-centre argument provides a new, shorter mathematical route for n=13.
The historical B≤79 terminal engines were **not rerun** here. Their scope must
be described as superseded by that independent argument, not as a fresh
successful execution of every old terminal. The inherited B79 *candidate
census* was executed as part of the B80 census program; that does not close its
terminal cases.

## Authenticated inputs

The release archive used for this audit has SHA-256:

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd
```

Its n13 package hashes are:

| Package | SHA-256 |
|---|---|
| B80 v76 | `9d4ea178221464adef2a20cd16954df910ed96dab21cabdf07d2ae98da68f904` |
| B81 v75 | `f9d6891fff833e7b6635cfdb216f16c9bda4a6fa1b898f8a2617cd8ccddb3fa2` |
| B82 v74 | `30c0462d32fdde3203099dea68ff27e4de9ec10f836675e6c485c60ece60364c` |
| B83 v65 | `dacc2e5f488dd7d66464af9d7710e7405be71c47e5202b0b25c3a1295bd87f84` |

The final integrity check compared 111 original source/table files with the
authenticated packages. All mathematical sources remained byte-identical.
The B83 operational wrapper changed only four worker-count arguments from five
to one. Hardened copies and statistics corrections are kept separately.
See [the source integrity record](results/source-integrity-final.json).

The environment was Python 3.12.14 and GCC 14.2.0 on Linux. Exact arithmetic,
integer masks, and rational certificates were used; no floating-point solver
result is substituted for an exact terminal decision.

## The local-domain ledger

The 214-row table is not obtained by subtracting only the 41 rooted exclusions
from the elementary domain. The complete ledger was recomputed as exact sets:

| Stage | Number of local rows |
|---|---:|
| Pair identity, Melchior, and Langer | 264 |
| After eight simplicial rows excluded by Cuntz | 256 |
| After the separate Shnurnikov exclusion | 255 |
| After the 41 rooted exclusions | 214 |

The 214 allowed rows and 41 excluded rows are disjoint and their union is
exactly the 255-row domain. Every one of the 1,560 rooted instances used to
exclude those 41 rows was executed anew: **1,560 NO, zero YES, zero timeouts**.
The original independent aggregator then accepted the newly produced record.

For the Cuntz step, vanishing Melchior defect means simpliciality. Cuntz's
classification and table give the eligible 12-line multiplicity rows
`(8,10,3,1)` and `(9,7,6,0)` when concurrency is at most five; the other displayed
12-line class has a six-fold intersection. This is an external classification
input, not a result established by this replay. See Cuntz, *Simplicial
Arrangements with up to 27 Lines*, Theorem 1.1 and the table on printed p.15,
[arXiv:1108.3000](https://arxiv.org/pdf/1108.3000),
[published DOI](https://doi.org/10.1007/s00454-012-9423-7).

The remaining row `(15,1,3,3)` is excluded separately. Shnurnikov's Theorem 3
applies to nontrivial pseudoline arrangements with no `(n−1)`- or
`(n−2)`-fold point. The dual arrangement here has 12 real lines and maximum
concurrency five, so those hypotheses hold. Substituting
`(t2,t3,t4,t5)=(d3,d4,d5,d6)` into the theorem gives

\[
2d_3+3d_4\ge16+d_5+5d_6.
\]

The excluded row would require `33 ≥ 34`. This checks both the numerical
exclusion and its geometric applicability. Primary sources:
[arXiv:1203.1296v1, Theorem 3, printed p.11](https://arxiv.org/pdf/1203.1296),
and the [published statement](https://link.springer.com/article/10.1007/s00454-015-9744-4).

An independent bitset dynamic program then examined every nonnegative profile
with triple count 286, B equal to 81 or 82, and at most four six-blocks. It used
no additional global inequality filters. All **36 raw B81 profiles** reduced
to the claimed seven, and all **40 raw B82 profiles** reduced to the claimed
eleven. Exact equality with the search domains is checked automatically.
The six-block bound itself was also checked anew by the inherited exact
arithmetic program (`minimum 21 > permitted 20`).
See [the complete census and ledger](results/aggregate-profile-census.json).

## Fresh terminal coverage

| Domain | Actual fresh coverage | Result |
|---|---|---|
| B80 local census | 14 inherited local profiles | Expected census reproduced |
| B80 residual searches | 695 branches, 63 batches, 5,829,152,493 nodes | Zero survivors |
| B80 k=12 Cuntz terminal | 161 cases, 121,195 nodes | Zero leaves |
| B80 rational certificates | 54,466 degree orbits | Exactly 135 residual inputs retained |
| B80 exact residual terminal | All 135 inputs, 549,599,752 nodes | Zero survivors |
| B81 five-block generation | 468 actual degree-case engine invocations | 49,595 systems regenerated |
| B81 four-block / line-21 terminals | Every newly generated system | Zero line-21 survivors |
| B82 pure enumeration | 419 local cases | Exactly six emitted systems |
| B82 pure line-22 terminal | All six systems, 7,104 full four-families | Zero line-22 survivors |
| B82 mixed enumeration | 4,741 degree vectors | Zero survivors |
| B83 hypergraph enumeration | 15,565,063 nodes, 96 labeled systems | Exact retained binary reproduced |
| B83 classification and obstruction | Isomorphism maps, algebra, line reduction, rooted cases | All final checks passed |
| Local v63 exclusions | 1,560 rooted instances for 41 rows | 1,560 NO; no timeout |

The B80 rational-certificate residual list was compared directly with the
exact-search TSV: both contain precisely the same 135 distinct inputs. The
strict replay retains each residual case's actual output and checks sequential
coverage from 1 through 135. It does not infer completion from an old transcript.

The B83 rooted subchecks produce `L24=19NO`, `L25=4NO`, `mixed=44NO`, and
`all-triple=3YES+21NO`. Those three intermediate YES results are expected
abstract candidates, not geometric counterexamples. The separately replayed
isomorphism and algebraic obstruction close the remaining case.

### B81 regeneration in detail

All 1,901 raw degree vectors were regenerated and reduced to 804 canonical
vectors. The 336 vectors with negative pair-intersection slack were excluded
by the explicit integer inequality, not by interpreting a crashed process as
NO. The other 468 vectors were passed to the original enumeration engine.

| k=b5 | Raw vectors | Canonical vectors | Negative slack | Fresh engine cases | Fresh five-block systems |
|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 1 | 1 | 0 | 0 |
| 8 | 4 | 3 | 3 | 0 | 0 |
| 9 | 70 | 61 | 49 | 12 | 384 |
| 10 | 324 | 142 | 83 | 59 | 35,326 |
| 11 | 786 | 368 | 176 | 192 | 13,418 |
| 12 | 570 | 151 | 20 | 131 | 295 |
| 13 | 146 | 78 | 4 | 74 | 172 |

The generation visited 620,824,015 nodes. Every emitted family was checked for
its size, distinct masks, five-point block size, intersections with the fixed
six-block, pairwise intersections, and the exact requested vertex degrees.
The fresh family sets then matched the retained sets exactly.

All 49,595 fresh systems entered the terminal checks. For k=9,10,11,12 there
was no complete four-block family. For k=13, exactly 42 full four-families
were found; all failed the necessary line-21 condition. Fresh terminal search
node counts, respectively, were 4,923,172; 88,418,919; 653,619; 579,192; and
2,961,456. The legacy k=13 `line_nodes` diagnostic is discussed below.

Detailed commands, input/output hashes, and per-case logs are retained in
[B80](results/B80/summary.json),
[inherited B80](results/B80-inherited/summary.json),
[B80 census](results/B80-census/summary.json),
[B81](results/B81/summary.json),
[B82](results/B82/summary.json), and
[B83/local v63](results/local-and-B83/summary.json).

## Operational defects and tested corrections

The archived B81 lower runner used an absolute `/mnt/data/...` executable path
and reused existing case JSON. Some terminal programs also accepted a missing
family file as an empty successful search. This exact missing-file behavior
was reproduced. It is a harness defect, not evidence of a geometric survivor.

The replacement runner requires `--fresh`, accepts an explicit engine path,
never reads retained case JSON, and rejects failed or incomplete engine output.
The hardened terminal copies enforce pinned original source hashes, validate
inputs, and check actual per-system coverage, final counts, survivor/exit-code
consistency, and witness completeness. Output errors fail with a nonzero exit.

Regression results: four valid original/checked engine comparisons; 52 negative
terminal cases; tampered-source rejection; a synthetic positive-exit contract
and four malformed-output rejections; stdout write failure; and the complete
k=9 regeneration over deliberately stale JSON and invalid stale family files.
That fresh regression again produced 384 systems from 12 engine cases and 49
arithmetic exclusions. See [the validation record](results/patch-validation/summary.json).

A separate one-line statistics correction resets the clique query's node
counter in the legacy 64-bit k=12 and k=13 engines. On k=13 system 163, both
versions produced 497,355 search nodes, seven full four-families, seven line
tests, and zero survivors. The inflated `line_nodes` diagnostic changed from
1,108,807 to 3,682. Search decisions and witness output were identical.
See [the counter correction](patches/counter-correction/summary.json).

Two errors in the newly written audit orchestration were corrected during this
audit: a tuple-index typo before B81 enumeration began, and a B82 assertion that
mistook a pre-filter candidate counter for the number of emitted families.
The latter continuation reused only the already completed commands of this
same fresh run. Original mathematical engine code was unchanged; no archived
result was substituted. The initial logs and the corrected comparison are
retained for provenance.

## Reproduction and interpretation

The portable toolset contains twelve scripts, plus separate tested patches.
See [the reproduction instructions](patches/README.md). Empty-work-directory
preparation and exact copying of the current scripts were exercised. The
component commands were actually executed in the main audit tree; the new
combined orchestrator is not presented as an additional second full replay.

The prepared-work guard authenticates all 3,086 immutable source/input files,
including nested packages and local classifier inputs, before and after the
portable run. It separately checks pinned inner ZIP hashes and the prepared
manifest checksum. Only explicitly generated outputs and Python bytecode
caches are excluded. Regression checks accepted the genuine manifest before
and after a lightweight stage, rejected four source/table/nested/local edits
and an added source, and confirmed that the orchestrator stopped before
search preparation on a modified source. All 17 directly supplied Python
helpers rejected `-O`. This orchestration hardening did not repeat a heavy
search. See [the authentication regressions](results/prepared-authentication/summary.json).

The evidence supports a much stronger statement than a checksum or an old
aggregate PASS: the recorded source searches were actually performed over the
specified domains. It does not establish a numerical probability such as
99.9%, eliminate the trust in the external geometric theorems, or constitute
formal verification of the C++ algorithms. The new short mathematical route
should be assessed separately and can avoid most of these historical
computations as proof dependencies.
