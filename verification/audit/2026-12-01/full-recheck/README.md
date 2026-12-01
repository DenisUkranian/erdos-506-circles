# Repository-wide follow-up audit — 1 December 2026

## Conclusion and exact scope

No new counterexample, false numerical theorem, or unsound mathematical
exclusion was established in the reviewed **current supported proof paths**.
The audit did find and repair three omissions in the finite replay coverage,
strengthened the handling of two legitimate fifteen-point terminal runs, and
corrected an evidence-archive inventory. These are concrete changes to what
the automated replay establishes. A previous success marker alone did not
establish the omitted prerequisites.

The independent ten-point certificate replacement has now passed its separate
gate: all 61 AA and 61 AB cases passed, and the full aggregate was authenticated.
The [completed result](../n10-cake-ci/46702530753-1/REPORT.md) is linked from
[STATUS.json](STATUS.json), which also preserves the earlier partial checkpoint.
Completion applies to the documented computational scope and does not turn
the written geometric reductions into Lean theorems.

The review started from commit
[`f4218f2`](https://github.com/DenisUkranian/erdos-506-circles/commit/f4218f2986492d3bfc9ef0df3af26cee8788bc57),
which had 721 tracked files. It covered the repository structure, supported
proof dependencies, critical search implementations, released assets, current
manuscript manifests, verification workflows and their evidence. That
inventory does not mean that every historical program was rerun or that every
sentence has been formally proved. Obsolete and withdrawn paths remain
historical material.

Concurrent upstream corrections through
[`2c55fb1`](https://github.com/DenisUkranian/erdos-506-circles/commit/2c55fb185f9ce33ae289804c48f4ba81793b39db)
were inspected and integrated. The new replay changes were published in
[`7348f3c`](https://github.com/DenisUkranian/erdos-506-circles/commit/7348f3cc4932a47a8c84ea34c480a10b287a523c).
The current finite driver requires **47 distinct command stages**, source
integrity, complete case inventories and strict failure controls.

The committed 47-stage run **passed**. All 19 additional validation checks
passed, all 1,892 original source files remained unchanged, and all 237
payload files in its retained evidence were independently authenticated.
The [full CI result and logs](../finite-ci/46710284268-1/REPORT.md) are preserved
in the repository. This finite result remains separate from the independently
completed 122-case certificate sweep.

## New findings and corrections

| Finding | Why the earlier replay was insufficient | Correction and fresh observation |
|---|---|---|
| Eight-point lower-bound census omitted | The n=8 Python invocation checked the attaining construction; neither it nor the n=9 dispatcher executed the leave census needed for the lower bound. | Compile and run the authenticated C++ census. Require all three types, labelled counts 1260, 560 and 35, and the actual displayed decomposition into two four-set boundaries. All passed. |
| Eleven-point B51 membership reduction omitted | Phase 1 called a geometric terminal containing three named membership tuples without first regenerating the claim that they exhaust the possible survivors. | Regenerate the ten degree sequences; enumerate all 32 systems; require 29 exclusions and three survivors; compare their complete mask tuples to the named geometric inputs. All passed. |
| Later eleven-point global domain not explicitly checked | The canonical generator computed profiles, but its main checks asserted only B48/B49. Later terminal domains were literal lists. | Authenticate the generator, regenerate its 88-row local domain and require the full B49–B54 lists, with counts 3, 5, 4, 6, 8 and 10 and no smaller B. All passed. |
| Fifteen-point combined log contained two complete terminal runs | The original CI driver expected thirteen rows in total. The frozen full dispatcher legitimately emits thirteen during support regeneration and thirteen during a subsequent fresh invocation. | Require two separately delimited, complete runs. Each must contain the exact thirteen IDs, no survivor, one candidate-domain count, correct node totals and matching deterministic data. Missing or repeated cases cannot be hidden by deduplication. |
| Thirteen-point ZIP inventory omitted its own manifest | The metadata gave 1,989 files and 16,217,764 uncompressed bytes without saying that these counts excluded the embedded manifest. | Record both scopes: 1,990 total members and 16,547,564 bytes; 1,989 payload members and 16,217,764 bytes; embedded manifest 329,800 bytes. The evidence ZIP is unchanged. |

The B51 census produced exactly these surviving systems:

| System | Executed geometric branch | Point membership masks |
|---|---|---|
| 20 | `DISJOINT` | 3, 5, 11, 21, 25, 30, 38, 40, 44, 48, 50 |
| 30 | `COLLINEAR` | 3, 12, 21, 21, 26, 26, 38, 38, 41, 41, 48 |
| 31 | `TRIANGLE` | 3, 12, 21, 22, 25, 26, 37, 38, 41, 42, 48 |

The terminal executes three named branches; it does not iterate its
`SURVIVORS` declaration. Both the source and those executed branches were
reviewed. The input-linkage assertion is supported by immutable source hashes
and this source review, not by assuming that an unused set declaration is
executed.

The degree caps `(13,11,9,7,4,0)` were also justified mathematically: the
middle entries follow from Melchior, the first uses ordinary-line parity,
and the last follows from the five-carrier incidence and pair-intersection
constraints. The new degree-domain guard checks the arithmetic domain; it
does not turn those geometric premises into a formal theorem.

## Freshly executed checks

| Component | Result established in this follow-up | Important boundary |
|---|---|---|
| Repository quick gate | Passed, including all 304 corrected n12 manifest entries, the complete n12 replay, and rejection of withdrawn legacy entry points. | This quick command does not execute every finite proof. |
| n=8 and n=9 | Attaining construction, newly included complete leave census, and supported nine-point finite branches passed. | Mathematical lower-bound reductions were reviewed separately. |
| n=10 non-SAT core | Fresh supported core passed; the 61 AA + 61 AB schedule and geometric reduction were reviewed. | The full certificate sweep has its own current status below. |
| n=10 complementary 5+5 metric terminal | New exact common-pole check passed all nine maximal families in eight angular states each: 72 cases. A second mathematical review checked the construction and reran it. | This branch-specific argument does not replace q=19 or the 122 SAT cases. |
| n=11 | Three phase replays, the complete B49–B54 domain, B51 census and input linkage, M3 regeneration, and independent B54 residue checks passed. All 16+34 general rooted eleven-line exclusions were rerun. | Published classification inputs and geometry remain explicit mathematical dependencies. |
| n=12 | Complete replay passed: 120 local candidates, 97 positive rows, 23 exclusions with 514 negative rooted jobs; complete degree and profile regeneration; both terminals; exact rational construction with 51 circles. | Pseudoline witnesses are not automatically Euclidean realizations. The corrected argument does not use fixed-initial-order rejection. |
| n=13 current short proof | Fresh arithmetic reduced 1,411 raw profiles to two, with K=6 and K=7. Four six-blocks require K≥10 and exclude both. | Uses the stated Melchior, Langer and twelve-line Cuntz inputs. It is independent of the old B≤79 and B80–B83 search chain. |
| n=13 supplementary historical computations | Fresh B80 degree generation; fresh B81 degree and local-domain generation; fresh k9 terminals; full B82 and B83 replay; strict wrapper controls. | Full heavy B80 residual search, B81 k10–k13 terminals and the 1,560-job local sweep were authenticated from retained earlier evidence, not rerun in this follow-up. |
| n=14 and n=15 replacement proofs | Fresh exact checks and written geometric review passed. The required nonnegative sums equal −28 and −5 respectively in a putative counterexample. | These are separate current arguments; they do not rehabilitate the withdrawn fourteen-point classifier. |
| n=15 archived computation | Full regeneration, independently reconstructed support census, strict readers and failure controls passed within the recorded finite replays. | The two complete D0 invocations are both checked. |
| n=16 and every n≥17 | Fresh exact checks and review of the weighted and large-carrier arguments passed. | The infinite range is supported by the analytic inequalities and monotonicity argument, not merely by a bounded numerical loop. |
| Independent Lean arithmetic | All nine theorems compiled afresh with Lean 4.30.0 and warnings treated as errors; all nine transitive axiom reports passed. | These are conditional arithmetic theorems, not a complete Lean formalization of the geometric result. |

For n=12, the complete supported profile reduction is
`920 → 42 → 13 → 2`. The B66 branch freshly enumerated 31,923 five-block
families, 8 final inputs and 74 completions. Independent line-clique maxima
were 14 in 20 completions and 15 in 54 completions, excluding the required
16 rich lines. Removing the formerly omitted `(7,8,4,0)` local row was
correctly rejected; three retired fixed-order engines returned noncertifying
exit code 64.

For the retained n13 evidence, all 1,989 payload hashes and 801 command/log
hashes were authenticated. The recorded B80 inventory covers 695 disjoint
branches and 5,829,152,493 search nodes. The recorded B81 inventory covers all
468 generation cases and all 49,595 terminal families, with identical
generation/terminal counts for k=9 through 13. These are checks of the
preserved evidence and its coverage, not claims of a second fresh execution
of the heavy searches.

## Ten-point certificate trust boundary

The previously documented C LRAT defect was independently reproduced:
three invalid proofs for a satisfiable two-clause formula were accepted by
the old C checker and rejected by the replacement CakeML checker. A valid
contradictory-unit control was accepted. Two retained real canonical LRAT
proofs were also rechecked against freshly regenerated, byte-identical CNFs.

The current runner correctly requires return code zero, the exact stdout
`s VERIFIED UNSAT\n`, and empty stderr. This is necessary because the pinned
CakeML executable can return zero on rejection. Six altered aggregate inputs
with recomputed hashes were rejected for semantic failures: missing case,
missing control, nonzero runner status, changed CNF command, extra checker
stdout, and checker stderr. An incomplete six-group union was also rejected
by the full aggregator, without producing a complete-result directory.

The completed native run is
[46702530753](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46702530753),
with source commit `ba31c66fdf6478f9bfffef8c363429e77dd90cbb`. Completed groups
are accepted only after verifying their GitHub artifact digests, complete
internal file indices, pinned tool bundle, runner commands, controls,
canonical case inventory and strict checker outputs. The earlier partial union
in `n10/ci-partial-independent.json` inside the evidence archive remains an
unchanged historical observation. The [full published union](../n10-cake-ci/46702530753-1/RESULTS.json)
contains all 122 cases; [STATUS.json](STATUS.json) records both the completed
result and the earlier checkpoint. The final group logs and aggregate passed
on 1 December 2026; the aggregate marker was emitted at 19:09:18 UTC.
The [original 18:13 UTC status](https://github.com/DenisUkranian/erdos-506-circles/blob/b59da3f5d83fe0f1bacaa3273138ffa3be1e4b88/verification/audit/2026-12-01/full-recheck/STATUS.json)
remains available at its immutable commit. Its 80-case observation has not
been relabelled as a complete result.

The optional new common-pole verifier uses exact arithmetic in
`Q(zeta_10)[r]`. For every one of 72 actual families/states, its selected
four-by-four minors have gcd `r*(r-1)^3*(r+1)^3`. This cannot vanish for
positive unequal radii. The coefficient rows are checked on all selected
support points, and their rank excludes both finite and infinite common
poles. No floating-point sampling is used. This closes a branch-specific
metric linkage directly, while leaving the separate SAT completion gate
unchanged.

The CakeML assembly was built and checked against its official release pins;
this audit did not rebuild the entire HOL4/CakeML formal development. The
large canonical proof traces are not all retained. Their recipes, hashes and
execution records support reproducibility, but a reader wanting a new proof
check must regenerate any removed trace. Formula unsatisfiability also does
not itself prove the completeness of the geometric reduction; that reduction
was reviewed as a separate obligation.

## Finite-run provenance and failure history

The initial CI run
[46703683414](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46703683414)
failed at the thirteen-versus-twenty-six-row parser check. The original
failure remains recorded. Upstream then supplied a successful 42-stage run,
[46705885601](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46705885601),
from source `b89b8b7b26ed052ea1548a2b00135573c40b5365`. Its 226-file artifact,
all included hashes, all stage statuses and unchanged-source result were
independently authenticated in this follow-up.

An initial local 42-stage replay completed every command stage but correctly
returned overall **FAILED** because the audit driver was being edited during
execution. The integrity guard reported the driver as the only changed
original source; canonical inputs and mathematical programs were unchanged.
Its exact executed driver, failure receipt and logs are preserved in the
evidence. This observation is not relabelled as an overall successful replay.

The final isolated 47-stage CI ran from the committed source:
[46710284268](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46710284268).
Its actual completion and authentication result are recorded in
[STATUS.json](STATUS.json), independently of the separate n10 run.

The committed protocol suite has 21 tests, including authentic census and
terminal outputs and malformed/missing/duplicate/positive-survivor cases.
Independent review additionally rejected 174 mutations of the earlier
protocol implementation, 38 degree-domain mutations and four frontier-guard
failure probes. The 174-probe record applies to the earlier recorded driver
hash; the final degree/frontier review and the 21-test suite apply to commit
`7348f3c`. The two golden log fixtures are tracked in Git and available to a
clean checkout.

## Mathematical and formal dependencies

The mathematical review checked inversion, generalized-circle block
intersections, restored-centre Melchior, the large-carrier counting bounds,
and the attaining construction. Melchior and Langer hypotheses were checked
against their stated primary-source presentation. The Cuntz classification
rows used in the eleven-, twelve- and thirteen-point arguments were compared
with [the published 2012 paper](https://doi.org/10.1007/s00454-012-9423-7),
including the completeness qualification excluding near pencils. The local
multiplicity bounds exclude those exceptional near pencils in the relevant
uses.

The standard-distribution Lean arithmetic has only `propext`,
`Classical.choice` and `Quot.sound` in the transitive axiom reports. It has
no `sorryAx` or new geometric axiom. Its hypotheses still need the written
geometric derivations. The independent manuscript starts at n=8; this work
does not claim a new independent proof of n=4,…,7.

The full Wrona development and removed integration workflow were not
reintroduced. Older optional external wrappers and attribution remain
available, as required by the repository's restoration policy. The external
full development was not rebuilt in this follow-up and is not used as a
premise of its independent finite arguments.

## Releases, documents and evidence

All nine public v1.0.3 assets were independently downloaded and checked
against their published sizes and SHA-256 values; ZIP members passed CRC
checks. The canonical archive is 14,134,351 bytes with SHA-256
`851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd`.
The nested base archive has SHA-256
`701659ae999fb6404d8624fb8a9d38a84d8faba6ccb583d24119357c28675d6a`.

The four current manuscript/source manifest entries and 304 corrected n12
manifest entries matched. The current 13-page manuscript and 11-page
supplement remain separate from the frozen release PDFs. They were not
recompiled or rewritten for these replay-wrapper changes. No historical tag,
release asset, manuscript title, repository name or existing download path
was changed.

The live GitHub Pages HTML was downloaded and matched the `gh-pages` source
exactly (4,005 bytes). All eleven inspected live destinations returned HTTP
200. Its primary archive link selects v1.0.3, and its current manuscript and
erratum links resolve correctly. The four dated publication artifacts were
also checked through fresh public downloads; all 21 entries in their two
source ZIPs match the current `paper/` sources. Thirteen root Markdown files,
46 relative-link occurrences and their inspected heading fragments passed.
The full observations and hashes are in `math/surface-check.json` in the
evidence bundle.

The final n10 publication required one metadata correction: its generated
`SHA256SUMS` initially contained a stale hash of its own previous contents.
The [checksum-only forward commit](https://github.com/DenisUkranian/erdos-506-circles/commit/eb24ec2d6cbba33197091c7d4180181febf4e6d9)
removes that self-entry; all proof archives, case records and other evidence
files are byte-identical. The original publication commit remains available.
The publisher and repeat-pack helper now exclude their own pre-existing
checksum/index files. The actual fresh proof groups were each packaged once,
so the repeat-pack defect did not affect this run.

The evidence bundle preserves source hashes, fresh logs, audit notes,
independent review receipts and the real failed local replay. A complete
per-member SHA-256 index distinguishes included evidence from excluded large
dependencies and executables. Sub-audit notes retain their original
checkpoint wording; this report and [STATUS.json](STATUS.json) give the
repository-wide final checkpoint. Precise scope takes precedence over an
isolated success marker.

Download the [evidence archive](followup-evidence.zip), inspect its
[per-file index](EVIDENCE_FILES.json), and verify the
[outer checksums](SHA256SUMS). The retained ten-point group observations omit
the large canonical CNFs, identifying every omitted file by size and hash;
the original complete group artifacts were authenticated before making this
bounded evidence subset. This subset is not an input archive for the full
certificate aggregator.

## Reproduction

Follow [the finite replay guide](../../../independent/replay/FINITE_REPLAY.md)
for the 47-stage command and its prerequisites. The principal commands from
the repository root are:

```bash
bash verify_repository.sh

python3 -I -B verification/independent/run_checks.py \
  --lean /path/to/lean-4.30.0-linux/bin/lean --n11-seven \
  --output /tmp/erdos506-independent-new

python3 -I -B verification/independent/replay/test_finite_terminal_protocol.py

python3 -I -B verification/independent/replay/run_finite_reaudit_ci.py \
  --work /tmp/erdos506-finite-work-new \
  --output /tmp/erdos506-finite-results-new --repo .
```

Use new output/work directories. The quick command requires the authenticated
release archive at `verification/Erdos506.zip`. The certificate replay has
separate build, storage and runtime requirements documented in
[CERTIFIED_REPLAY.md](../../../independent/replay/CERTIFIED_REPLAY.md).

This is an auditable mathematical/source review with exact computational
evidence and disclosed limits. It is not a calibrated numerical probability
of correctness or a claim that withdrawn historical proofs became valid.
