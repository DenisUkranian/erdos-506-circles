# Correction of the twelve- and fourteen-point proof paths

For the proof now used for each value, see the [current case table](README.md#proofs-by-case). The dated corrections and their witnesses follow below.

Date: 30 November 2026. Corrected version: `v1.0.3`.

**2 December 2026.** The [manuscript revision](publication/2026-12-02/README.md) corrects the attribution of the finite cases, the description of the n=17,18 endpoint calculations and the scope of the n=10 and historical n=13 certificates. The [audit](verification/audit/2026-12-02/README.md) documents the evidence and replay limits.

**Follow-up, 1 December 2026:** the full formalization recently imported into
`formalization/` has been removed, restoring the preceding repository structure.
The historical error record, corrected `n=12` proof, earlier individual checks
and optional external replay wrappers remain. A new
[audit addendum](verification/audit/2026-12-01/README.md) records additional
eleven-point proof-coverage gaps, defective lower-level input handling, and
their reviewed replacements. Independent
[restored-centre arguments](verification/independent/README.md) now establish
`n=13,14,15` without relying on Wrona's all-`n` theorem. The account below
describes the frozen `v1.0.3` correction; its release bytes are unchanged.

**Later replay-coverage correction, 1 December 2026:** the
[repository-wide follow-up](verification/audit/2026-12-01/full-recheck/README.md)
found that the finite driver omitted the eight-point leave census and the
eleven-point B51 membership reduction, and did not explicitly check the full
B49–B54 profile domain. These prerequisites were regenerated successfully and
added to the mandatory 47-stage replay. The fifteen-point log protocol now
checks each of its two complete thirteen-terminal runs separately. A ZIP
inventory count was also clarified without changing the archive. These
findings concern replay coverage and reporting; no new numerical counterexample
was found. The separate ten-point replacement-certificate sweep retains its
own explicit completion status.

The audit of the `v1.0.2` verification archive found two substantive errors in
its proof path for `n=12`, and further substantive errors in its `n=14`
computational certificate. The old programs' successful completion did not
establish those cases. The corrected twelve-point proof replaces the affected
path and retains **`f(12)=51`**. The fourteen-point computational certificate
is withdrawn from the active proof path; the checked independent Lean proof
supplies **`f(14)=73`** and the full numerical formula.

The audited predecessor is `Erdos506.zip`, SHA-256
`100316dcf37b1f424cf93df9e36ab539a3e97c3fdb05c87d641fd181bffd6298`.
The corresponding published manuscript section and computational supplement
also require this correction.

## 1. A realizable local row was omitted

The local degree row `(d3,d4,d5,d6)=(7,8,4,0)` was missing from the allowed
table. It is not merely an abstract arithmetic possibility: an exact rational
configuration realizes it after inversion. The incompatible old slack
`3*sum(d)-58` is negative on that row. The corrected enumeration uses the
nonnegative slack `3*sum(d)-57` and the consistent total slack `3*inc-684`.

The legacy filenames are deliberately retained, but their numeric suffixes
are now historical labels:

| Existing filename | Corrected content |
|---|---:|
| `local/n12_candidates_118.tsv` | 120 candidate rows |
| `local/n12_allowed96.tsv` | 97 locally allowable rows with witnesses |
| `local/n12_impossible22.tsv` | 23 rows excluded by exhaustive rooted searches |

The additional candidate `(12,1,5,1)` is excluded by fresh searches over all
24 rooted instances. In total the corrected local classification checks 514
negative rooted instances. An allowable-sequence witness is a local
pseudoline certificate; it is not, in general, an assertion of Euclidean
realizability.

For the historical 25-profile frontier, the complete corrected enumeration
has 39 degree tables, 18 nonempty profiles, and 37,850 degree vectors. The old
total was 4,483 vectors, including the special profiles; the old figure 4,479
counted only the general branches.

## 2. A fixed initial order did not certify nonallowability

The former `B=68,r=2` test fixed the initial label order of an already
specified incidence system. Failure from that order was incorrectly used to
exclude all orders. A positive control and a relabeling of the same system
receive different answers from that test, although an explicit allowable
sequence exists for the relabeled system. Related terminal calls used the
same invalid inference.

The claim that all 50,400 rooted stars are nonallowable is withdrawn. The old
source paths remain available for inspection, but their command-line entry
points return a noncertifying error instead of an impossibility marker. The
supported proof path does not call them or consume their historical outputs.

## 3. The replacement argument

After inversion at a selected point, restore the centre and apply Melchior's
inequality to the resulting noncollinear point set. This gives the exact
identity and inequality

\[
\kappa_p=11+\sigma_p-\sum_{s=3}^{6}s\ell_s(p)\ge0,
\qquad \sigma_p=d_3(p)-d_5(p)-2d_6(p)-3.
\]

The geometric proof counts the new ordinary radial lines and the change in
each existing radial line's multiplicity. It is included in full; this is
not an empirical inequality inferred from the finite tables.

The corrected main route starts from all 920 profiles permitted by the
carrier, triple-partition, and elementary line bounds. Its exact local
domain contains 129 rows after the explicitly stated incidence,
classification, and local exclusion inputs. Complete integer composition
leaves 42 profiles, the global restored-centre bound leaves 13, and the
composition with local line degrees leaves two. Fresh geometric and
completion checks exclude both:

- `B=65`, profile `(24,39,0,2)`: all carrier intersections, chord classes,
  gluings, and required line layers are checked. A positive sum-of-squares
  identity independently verifies the final quartic obstruction.
- `B=66`, profile `(32,27,6,1)`: 31,923 five-block systems reduce to eight
  candidates and 74 exact completions. Every completion has line-clique
  number at most 15, whereas at least 16 rich lines would be needed.

The main route no longer assumes the inherited reduction to `B=67,68,69`.
For additional compatibility coverage, the corrected old frontier is also
checked: a negative restored-centre budget excludes 37,324 vectors and a
residue inequality excludes the remaining 526. No new heavy packing search
or fixed-order rejection is needed for these vectors.

The external mathematical inputs are named precisely: real Melchior,
the applicable Langer incidence bound, and Cuntz's eleven-line simplicial
classification with maximum multiplicity five. The four elementary
projective exclusions are reproduced with their finite checks. See
[`verification/n12/COMPLETE_DOMAIN_PROOF.md`](verification/n12/COMPLETE_DOMAIN_PROOF.md)
and the corrected manuscript section.

## 4. The fourteen-point certificate is withdrawn

The legacy `sigma1/root_local12.cpp` counted the initial root crossings twice.
Across its 86 jobs, the initial permutation already contains between 6 and 19
crossings, but the remaining event budget was still set to all 66 crossings
of the twelve wires. Every branch therefore exceeds the final pair budget;
its `NO` output did not prove the asserted mathematical exclusion.

In an isolated diagnostic copy, correcting the budget and considering cyclic
root-group orders yields an explicit positive pseudoline trace for

```text
t = (11,9,5,1,0)
a = (4,2,0,1,0)
root groups = (1,1,2,1,2,1,4)
```

An independent Python checker verifies its 19 finite reversal events, the
initial 8 plus remaining 58 crossings, the final reverse permutation, and
all 78 pairs of the 13 projective pseudolines exactly once, including the
root line. The resulting multiplicities have Melchior defect one. Four
deliberately corrupted traces are rejected. The diagnostic search stopped
after the first verified positive result; it is not a claimed full rerun of
all 86 corrected jobs. The trace, checker, source, and exact search scope are
in [`verification/audit/n14/sigma1_positive/`](verification/audit/n14/sigma1_positive/).

This disproves the old universal allowable-sequence exclusion. It does not
establish straight-line realizability, so it is neither a real configuration
with fewer than 73 circles nor a disproof of the numerical result. The real
sigma-one exclusion cannot be inferred from the invalid search.

A separate audit found unsupported coverage assumptions for cyclic root
orders in `root_generic13` and the quota scans. The affected lower-bound
and terminal deductions must not be certified by their old logs. The
all-286 placement cross-check is a different computation and does not
repair these missing premises. See [the scope audit](verification/audit/n14/SCOPE_AUDIT.md).

Both old top-level fourteen-point replay scripts and the sigma-one coverage
checker now stop with exit code 64 and an explicit noncertifying message.
Their paths are preserved. Historical bodies and logs remain available for
inspection, and conditional subcomputations are not promoted to a complete
proof. The active full dispatcher instead executes the independent formal
proof described below; an archived log alone cannot satisfy that stage.

## 5. Other verification repairs

The `n=14` quota scanner previously treated an unsuccessful or unrecognized
solver response as a negative answer. It now stops on a nonzero return code,
timeout, malformed output, or unresolved result. The regression test
`ROOT_QUOTA13=/bin/false` must fail before any all-dead summary is issued.
The ordinary solver path is checked separately. This operational repair
does not resolve the mathematical root-order coverage defect just described.

The `n=15` five-orbit terminal reader could accept missing or empty input
files and finish after checking no families. It now checks file opening,
integer parsing, index ranges, family lengths, uniqueness, and exact orbit
counts `1,2,1,9` (13 total). The real input passes; missing, empty, and
truncated inputs fail. The enumeration algorithm and actual orbit data are
unchanged.

The fresh critical replay used Python ZIP extraction, which dropped the
executable modes needed by nested `n=10` shell runners. It now uses the same
mode-preserving extraction as the canonical full replay.

The corrected outer proof and packaging entry points reject optimized `-O`
execution. Required assertions must remain enabled throughout a replay; some
archived inner helpers rely on assertions without checking `__debug__` themselves.

## 6. Formal verification and its scope

The audit compiled Rafał Wrona's independently developed Lean proof of the
exact minimum for every `n >= 4`, including both lower bounds and attaining
constructions. Separate audit wrappers state the numerical formula literally
over finite subsets of `EuclideanSpace ℝ (Fin 2)` using Mathlib's
`Collinear`, `Cospherical`, `Sphere`, and set cardinality. The twelve-point
lower bound, restored-centre lemma, count bridge, and literal fourteen-point
lower bound 73 were checked explicitly. Geometric-principle hypotheses are
discharged inside the proof.

The source is pinned to commit
`f647646e77e48c10cf7928d5203214b520537506` of
`rafalwronapl/erdos506-review-package-2026-08-16`, with Lean 4.30.0 and the
recorded Mathlib revision. The disclosed patch changes imports in eight
files and preserves all original theorem statements and proof bodies. It
is not a formalization newly authored by this repository's correction.

The successful axiom audit reports only `propext`, `Classical.choice`, and
`Quot.sound`. This checks the formal mathematical statement. It does not
certify the Python/C++ implementations or make the superseded computational
argument valid. Exact source pins, the disclosed import-only patch, entry
points, commands, and successful logs are recorded in
[`verification/lean/README.md`](verification/lean/README.md).

## 7. Existing names and links

The repository name, manuscript titles, and existing source paths are
unchanged. The canonical archive is still named `Erdos506.zip`; the main and
supplement PDFs keep their existing names. Historical tags and release
assets are retained, so their links remain usable and their checksums remain
meaningful. A link pinned to an old release identifies those historical
bytes; the current README and latest release identify the corrected proof.

This correction addresses real proof defects. The counterexamples found in
the audit refute intermediate exclusions, not the asserted values of `f(12)`
or `f(14)`.
The corrected conclusion rests on the replacement proof and its stated
checks, not on the predecessor's successful run markers.
