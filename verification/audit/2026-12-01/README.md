# Fresh project audit — 1 December 2026

**Later follow-up:** [the repository-wide recheck](full-recheck/README.md)
adds three finite-replay coverage repairs and independent verification of the
replacement-checker protocol. Its expanded 47-stage finite run passed. The
separate 122-case ten-point sweep and final aggregate also passed. The
[time-stamped status](full-recheck/STATUS.json) preserves the earlier partial
checkpoint and links the completed evidence.

**Completed within the documented scope.** The final inventory links the actual fresh n10 certificate replay, finite-case computations, n12 and n13 evidence, arithmetic Lean checks, optional external comparison, and document/release checks. Historical exclusions and the boundaries below remain explicit.

**Checker correction:** the original C LRAT checker falsely accepted invalid proofs. Its previous success messages are superseded. After the local execution interruption, all 61 AA and all 61 AB canonical n10 cases were regenerated and checked again with the replacement CakeML checker in the recorded remote run. The failed and interrupted attempts retain their actual status. See [the defect, reproducer and current protocol](LRAT_CHECKER_CORRECTION.md).

## Scope and repository restoration

The project was checked from a fresh checkout and an independently downloaded
copy of the corrected public release. Historical success markers were not
accepted as fresh executions. Mathematical reductions, input-domain coverage,
search results, certificate checks, formal arithmetic, and packaging were
examined separately.

The newly vendored full Wrona development and its integration workflow were
removed in commit
[`ca4b7c301ff0c5daa46d18bb07afc858c3fad533`](https://github.com/DenisUkranian/erdos-506-circles/commit/ca4b7c301ff0c5daa46d18bb07afc858c3fad533).
Its tree is exactly `4d31563401d948288e8c8a9784c3c6526aef8234`, the tree of
pre-integration commit `47c99a5b049dd8e448f5840a2f8d1d9396e73106`. The removal
was an ordinary forward commit, not a history rewrite.

This preserves the corrected twelve-point argument, individual verification
packages, prior optional external replay wrappers, errata, repository and
manuscript names, historical tags, asset filenames and old links. It does not
restore the invalid pre-correction twelve- or fourteen-point proof paths. The
previous full import remains identifiable in Git history; no claim is made
that its history or all references to its author have been erased.

The public release audited here is `v1.0.3`, with archive SHA-256

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd
```

Later manuscript and independent-check additions belong to the current source
revision, not to that immutable ZIP. No release asset was silently replaced.

## New independent mathematical routes

The complete mathematical review is in [MATHEMATICAL_REVIEW.md](MATHEMATICAL_REVIEW.md).
The new proof notes and runnable checks are in
[../../independent/](../../independent/README.md).

| Case | Independently checked argument | Boundary |
|---|---|---|
| `n=11`, `B=54`, three five-blocks | Complete Venn-region regeneration gives 15 types with the three blocks labelled and exactly seven orbits under block permutations; all seven are linked to fresh terminal runs. | Point labels have already been factored out. This reconstructs the previously retained precursor census. |
| `n=11`, `B=54`, four, five or six five-blocks | Restored-centre budget, two elementary residue inequalities and a final parity contradiction. | Replaces the corresponding orbit/first-completion coverage dependencies. |
| `n=11`, `B=54`, seven five-blocks | Restored-centre residues reduce to two general eleven-line exclusions; all 16+34 rooted instances were rerun. | Uses no twelve-point theorem or archived negative summary. |
| `n=12` | Corrected complete domain `920 -> 42 -> 13 -> 2`, followed by both fresh finite terminals and an attaining construction. | Still a computer-assisted geometric proof with named external inputs. |
| `n=13` | Restored-centre inequalities leave two profiles; intersections of four six-blocks contradict both. | Uses Melchior, Langer and the explicitly stated twelve-line Cuntz classification rows. No old `B<=79` chain or `B=80,...,83` search is needed. |
| `n=14` | The nonnegative expression `20K+15A+28U+12b5+18b6` equals `-28`. | Uses Melchior and Langer, not the withdrawn local classifier, quota search or external all-`n` theorem. |
| `n=15` | The nonnegative expression `10K+20A+30U+23b3+2b4+10b6+25b7` equals `-5`. | Uses Melchior and Langer; no orbit census or finite classification is needed for this replacement. |

Here `K` is the sum of local Melchior slacks, `A` the sum of locally rounded
Langer incidence slacks, and `U` the necessary bound obtained by restoring the
inversion centre. The proof notes establish the geometric hypotheses and the
attaining constructions. A linear identity alone would not establish those
premises.

The ordinary geometric reductions for `n=8,9,10,16` and the uniform range
`n>=17` were also reviewed. No additional concrete gap was identified in their
reviewed chains. This conclusion is conditional on the named literature
theorems and the explained completeness of the finite search domains. The
independent manuscript starts at `n=8`; it must not be described as a new
independent geometric proof of `n=4,...,7`.

## Fresh computation coverage

The machine-readable [completed inventory](RESULTS.json) links the following durable evidence:

- [Fresh n10 native/DRAT/CakeML union](n10-cake-ci/46702530753-1/REPORT.md), including all 122 per-case records and their canonical CNFs.
- [Expanded finite replay](finite-ci/46710284268-1/REPORT.md): all 47 required command stages and 19 additional checks, including the complete eight-point leave census, eleven-point B49--B54 domain and B51 membership linkage. The full M3 census, both thirteen-terminal D0 runs, the D0 census and strict h6/h7 controls passed; all 1,892 original sources remained unchanged.
- [Earlier finite replay](finite-ci/46705885601-1/REPORT.md): the successful 42-stage predecessor remains preserved with its original scope. It did not execute the five commands later added for those three coverage repairs.
- [Complete n13 replay](n13/N13_FRESH_AUDIT.md), its [result inventory](n13/RESULT_INVENTORY.json), and its checksummed evidence archive. The archive contains 1,989 payload files plus one embedded manifest, or 1,990 total ZIP members; the [archive metadata](n13/EVIDENCE_ARCHIVE.json) distinguishes both scopes.
- [Root evidence archive](ROOT_EVIDENCE.json), containing the complete corrected n12 run, independent arithmetic/Lean checks, structural regressions, document/release checks and the separately completed optional external formal replay.

Every component keeps its actual source revision, commands, scope and execution results. The n10 and finite CI evidence was checked after publication before being incorporated into the main branch. Historical material is not relabelled as a fresh execution.

The following entries distinguish actual fresh work from preserved historical material.

| Component | Fresh execution and result |
|---|---|
| Repository quick and structural gates | Passed, including the corrected twelve-point replay, noncertifying old fourteen-point entry points and negative controls. |
| `n=8` | Exact construction and finite checks passed. |
| `n=9` | All ten DFS branches passed. |
| `n=10`, non-SAT core | Fresh core replay passed. |
| `n=10`, canonical SAT cases | **Passed: all 61 AA and 61 AB cases**, with fresh canonical CNFs, native UNSAT proofs, two DRAT stages and exact CakeML acceptance. The independent aggregate validator checked the complete unique union. |
| `n=11` | All three supported phase replays passed; the missing M3 precursor was independently regenerated, and new B54 replacements cover the identified old completeness gaps. |
| `n=12` | Full corrected replay passed, including the 31,923-family B66 census, eight terminal inputs, 74 completions, independent line-clique checks, local classification and the exact upper bound 51. |
| `n=13`, B80 residual | All 695 branches passed: 5,829,152,493 five-block search nodes, no survivor. |
| `n=13`, B81 | All 468 nonnegative-slack degree cases generated afresh; all 49,595 five-block systems matched exactly and passed fresh terminals. The k13 terminal found 42 full four-families and zero line-21 survivors. No cached case result was accepted. |
| `n=13`, B82 | All 419 pure cases, six resulting five-block families, all 7,104 four-block completions and all 4,741 mixed degree cases freshly checked; no line-22 survivor. |
| `n=13`, B83 and local v63 | Fresh B83 replay passed. All 1,560 local rooted jobs returned exhaustive NO; no timeout was accepted. |
| `n=13`, historical B<=79 | Not represented as freshly rerun. The new complete short proof replaces this dependency. |
| `n=14`, old computation | Explicitly withdrawn. The doubled root budget was reproduced; a positive pseudoline trace and four damaged-trace controls were independently checked. |
| `n=15`, old computation | Full fresh regeneration passed. The previously retained D0 census was independently reconstructed: all 14 supports, 1,080 labelled families and all 384 cube automorphisms. |
| `n=16` and `n>=17` | Fresh exact arithmetic and symbolic checks passed; mathematical reductions reviewed separately. |

### SAT certificate scope

The [completed n10 CI report](n10-cake-ci/46702530753-1/REPORT.md) records **122 unique canonical cases: 61 AA and 61 AB**. All formulas were regenerated from the archived, checksum-pinned generator and the two canonical schedules. The preparation job recorded their hashes before the separate group jobs ran; every accepted group reproduced those same bytes.

Each accepted case completed five ordered stages: CNF generation, native CaDiCaL UNSAT with a proof, DRAT proof reduction/validation, a second DRAT check that produced LRAT, and CakeML LRAT checking. Every proof check used the complete original CNF. CakeML acceptance required exit code zero, exactly `s VERIFIED UNSAT\n` on stdout, and empty stderr. Exit code zero alone is insufficient for this checker.

The native solver is CaDiCaL 2.1.3 at official commit `f13d74439a5b5c963ac5b02d05ce93a8098018b8`; DRAT-trim is pinned to `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`; the replacement checker is official cake_lpr at `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`. The preparation manifest records the actual binary hashes. The released CakeML assembly and supporting source checksums were verified and the assembly was built; the full upstream HOL4/CakeML proof development was not rebuilt.

All fourteen tool controls passed in every selected group. They include satisfiable formulas, valid proofs, fabricated empty-clause proofs, and the counterexamples that exposed the old C LRAT checker. The independent aggregate validator checked the exact canonical union, source and binary identities, command chains, log hashes, actual stdout/stderr, original CNFs, proof metadata and packaged-file inventories. A partial run cannot receive the complete 122-case marker.

Large proof traces were removed only after successful checks and after recording their hashes, sizes and regeneration commands. The evidence retains all canonical CNFs and execution logs, plus bounded compressed proof samples; it does not distribute every large proof. Included compressed samples were fully decompressed and checked against their recorded hashes and lengths.

The earlier C LRAT success messages are superseded, and interrupted or failed attempts remain historical observations. The initial signal-9 failures and the earlier trace-retention defect are not counted as certificates. The [checker correction](LRAT_CHECKER_CORRECTION.md) explains the defect and the replacement. The separately preserved [injected checker-failure control](evidence/n10-retention-control.json) established rejection and trace retention, not a mathematical result.

Certificate checking establishes unsatisfiability of the generated CNFs. The geometric translation and completeness of the finite case split remain separate reviewed mathematical obligations; this computation is not a complete Lean formalization of the geometry.

## Additional defects found and their treatment

| Finding | Why it matters | Treatment |
|---|---|---|
| The initial C LRAT checker accepted invalid empty-clause proofs for a satisfiable formula. | Its success messages could not establish an independent proof check. | All 122 canonical cases regenerated and checked with the official pinned CakeML replacement; invalid-proof controls, exact acceptance and full evidence authentication required. The old outputs remain superseded. |
| An old n11 M6 search stops at the first incidence completion. | A single witness does not prove that every completion falls under the coordinate obstructions in the accompanying note. | Replaced by the independent residue/parity argument. The old universal inference is not rehabilitated. |
| Missing producers for parts of the n11 B54 support census. | Rerunning the phase script did not regenerate the universality claims. | M3 fully regenerated; M4--M7 given the separate replacements above. |
| The first finite driver omitted the n8 leave census, n11 B51 membership reduction and explicit B49--B54 profile-domain verification. | Its success did not establish these lower-bound prerequisites. | Five commands were added; the expanded 47-stage run regenerated all three components and linked the three B51 survivors to the executed geometric branches. |
| B81 aggregate documentation claimed full count regeneration. | The released aggregate mainly reads retained exact outputs. | Wording corrected; a separate authenticated fresh replay is supplied. |
| Old B81 lower runner used an absolute `/mnt/data` engine path and cached JSON. | A replay on another machine could fail or silently reuse an earlier result. | Portable runner requires explicit fresh execution and validates every emitted family. |
| Old B81 terminal could accept a missing input as zero processed systems. | A vacuous search could look successful at the lower-level entry point. | Separate strict wrappers validate inputs, processed counts and output contracts. |
| Two old n15 residue helpers accepted missing/truncated inputs and returned success even for positive survivors. | A shell runner relying only on the exit code could accept a failed verification. | Reviewed strict readers and nonzero failure exits; genuine regenerated data and malformed-input controls checked. |
| Old n13 k13 `line_nodes` repeatedly added a cumulative counter. | The reported work total was inflated, although the search decision was unaffected. | Separate counter correction, checked on a case with actual complete four-families. |
| Repository wrapper forwarded relative Lean paths after changing directories. | Valid user paths resolved against the temporary extraction instead of the caller's directory. | Paths are normalized before internal directory changes; isolated forwarding regressions cover the behavior. |
| The project site's main archive link still selected `v1.0.2`. | Readers following the primary link received the withdrawn proof version. | Changed the primary link to `v1.0.3` and published an explicit erratum notice; the successful deployment and live page bytes were checked. The page address and all historical assets are preserved. |
| Two new packaging paths could include an older copy of their own checksum/index file. | Publication could emit a stale self-checksum; manually repacking an existing group could create a recursive index and duplicate ZIP entry. | The self-entries are excluded. This run's final publication removes only the stale checksum-list self-entry; actual proof archives, CNFs and case results are unchanged. Current groups were each packed once from new output directories. |

The strict replay changes are kept in `verification/independent/overrides/`.
The n13 replay and strict B81 wrappers are packaged with their self-contained
[n13 report and reproduction instructions](n13/N13_FRESH_AUDIT.md).
The frozen `base-overrides/` and `archive-overrides/` builder inputs are not
silently changed, so reconstructing `v1.0.3` still means reconstructing the
same historical bytes.

## Lean boundary

The small independent file `RestoredCentreArithmetic.lean` compiled with Lean
4.30.0 and warnings treated as errors. All nine transitive axiom reports use
only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorryAx` or
additional declared assumption hidden in a new axiom.

These theorems prove integer consequences under explicit hypotheses. They do
not define arbitrary real point configurations, count their circles, prove
Euclidean inversion, or formalize Melchior, Langer, Cuntz or the completeness
of the C++ sweeps. The complete geometric theorem is therefore **not fully
formalized by these nine Lean theorems**.

The pre-existing optional external replay in `verification/lean/` is a separate
comparison with Wrona's pinned development. The fresh build, all eleven live
endpoint axiom reports, and the optional empty-environment replay through
`leanchecker --fresh Erdos506.Canonical` all completed with exit code zero.
The latter took 1,733.09 seconds. See the separate
[external-replay record](evidence/optional-external-lean.json).
It uses Lean's same kernel, not a second kernel implementation. These checks
are not premises of the independent finite arguments or a formal translation
of the old Python/C++ code. The external sources were used in a temporary
checkout and were not reimported into this repository.

## Source, release and document checks

All nine public `v1.0.3` assets were downloaded and checked against their
published lengths and SHA-256 values. Both historical source ZIPs were rebuilt
from the restored pre-integration tree and matched their frozen checksums.
The source changes made later in this audit intentionally have new hashes.

The current manuscript and supplement were compiled through three passes and
rendered for visual review. The current draft has 13 and 11 pages, respectively;
the published `v1.0.3` PDFs remain the original ten-page documents. No historical
PDF filename or download target was overwritten. Final source/build/render
hashes are recorded in the [current manuscript manifest](evidence/current-manuscript-assets.json) and [PDF review record](evidence/final-pdf-qa.json).

Existing workflows and citation metadata were inspected. The old manual full
workflow checks the frozen release and an externally prepared Lean checkout;
it is not CI coverage of the new independent source files. Workflows named
`frozen-v100` are historical reproducers and can reproduce withdrawn success
markers. Those markers are not current mathematical certificates.

The new dedicated n10 and finite workflows are separate, authenticated fresh
replays. Their completed evidence records retain the source revision and all
actual commands. Initial preparation and log-inventory errors were corrected;
the failed attempts keep their failure status in [the final inventory](RESULTS.json).
No failed attempt was promoted to a mathematical certificate.

## Reproduction and interpretation

Start with [the independent-case README](../../independent/README.md). It gives
the exact scope of the Python arithmetic, optional Lean compilation and
additional fifty-job eleven-point terminal. The
[portable n10/n11 replay guide](../../independent/replay/CERTIFIED_REPLAY.md)
records source pins, native tool builds, full and partial modes, and storage
of certificate evidence.

A completed audit means that the stated checks finished and the stated
arguments were examined. It is not a calibrated numerical probability such as
99.9%, an assertion that every historical file is valid, or a substitute for
independent mathematical refereeing. The versioned error record remains part
of the result.
