# Final release audit — v1.0.3

This record describes the tagged release. The [case table](README.md#proofs-by-case) identifies the proofs used by the current manuscript.

Date: 30 November 2026. The corrected archive is `Erdos506.zip`, SHA-256 `851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd`.

## Conclusion and correction boundary

The audit found substantive proof defects in the predecessor: a missing real local row and an invalid fixed-order exclusion for twelve points, and an inconsistent event budget plus uncovered root orders in the fourteen-point computational route. Its old successful execution markers did not prove those steps. [ERRATA.md](ERRATA.md) records exact witnesses, affected dependencies, and the repair.

The new twelve-point argument proves the lower bound through a full stated domain and fresh terminals, with an exact construction giving equality. The old fourteen-point top-level certificate is withdrawn; an actually compiled, independently authored Lean proof supplies its mathematical conclusion and the full exact minimum. No numerical counterexample to the formula was found. The audit does not assign an empirically unsupported probability of correctness.

## Completed mathematical and computational checks

| Component | Completed verification | Scope and limitation |
|---|---|---|
| Twelve-point local repair | 120 candidate rows, 97 allowable rows, 23 excluded rows, all 514 negative rooted jobs; exact real witness for the formerly omitted row | Local allowable witnesses concern pseudolines; Euclidean realizability is claimed only where separately proved |
| Twelve-point complete lower bound | All 920 initial profiles; exact reduction 920 → 42 → 13 → 2; fresh B65/B66 terminals | Uses the explicitly stated Melchior, Langer, and Cuntz inputs and reproduced elementary exclusions |
| Twelve-point terminals | B65 carrier intersections, 360 chord partitions, four orbits, 36 gluings, line layers, and an independent positive quartic identity; B66 31,923 families and all 74 completions checked | The invalid fixed-order engines are not called |
| Twelve-point equality | Exact rational construction: 12 distinct points, 51 proper circles, five rich lines | Exact arithmetic, not floating-point sampling |
| Corrected historical n12 frontier | All 39 tables regenerated: 37,850 vectors; 37,324 excluded by the restored-centre budget and 526 by the residue inequality | Additional compatibility coverage; the main proof no longer assumes that old frontier reduction |
| Independent Lean mathematics | Canonical exact theorem for every n ≥ 4, separately written literal Euclidean formula, n12 lower bound and restored-centre inequality, n14 lower bound 73, count bridge and constructions | Standard transitive axioms only; not a formal verification of the Python/C++ archive |
| Eight and nine points | Independent exact eight-point construction count; fresh nine-point branches in the initial full run | See raw initial-run and independent-geometry evidence |
| Ten points | All 61 AA and 61 AB canonical WASM cases completed: 40 AA in the first run, then 21 AA plus 61 AB in the recorded continuation; source hashes and all 82 continuation CNF hashes retained | Computational UNSAT replay; no new independent SAT proof-certificate checker is claimed |
| Eleven points | Fresh execution of all three canonical phases: B48–B53, B54–B55, B56 | Exact package replay, together with the independent formal statement |
| Thirteen points | B80, B81, B82 retained-certificate/source checks; B83 audit with fresh small enumeration and exact projective terminal checks | The original billion-node searches were not all regenerated; this is not a fresh exhaustive replay of every exploratory search |
| Fourteen-point old computation | Its old extended runner was reproduced, then shown to be noncertifying; positive pseudoline trace independently checked | Old PASS log is retained only as historical execution evidence; the trace is not asserted to be straight-line realizable |
| Fifteen points | Fresh five-phase independent runner; real-data replay after orbit-reader hardening; missing/empty/truncated/malformed inputs rejected | Enumeration unchanged; exact expected orbit counts enforced |
| Sixteen and all n ≥ 17 | Canonical exact verification and independent algebra/dual checks | Analytic proof inputs and independent Lean endpoint are distinguished from finite computation |

The first full predecessor run was deliberately interrupted to prioritize the proof defects and formal verification. Its outputs are preserved, and later continuation runs are separately identified. This report does not misdescribe a collection of completed component checks as one uninterrupted new invocation of the old full dispatcher.

## Independent formal evidence

Source: Rafał Wrona, `rafalwronapl/erdos506-review-package-2026-08-16`, commit `f647646e77e48c10cf7928d5203214b520537506`.

Toolchain: Lean 4.30.0. Mathlib: `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The reproduction script checks the pinned dependency revisions and exact allowed source changes. The eight changed upstream files differ only in imports; original theorem statements and proof bodies are byte-checked against the frozen Git objects.

The full Canonical build completed successfully, followed by the literal real-plane theorem and explicit n12/n14 wrappers. The portable reproduction CLI was then run successfully against the original source and the prepared isolated worktree. Eleven requested transitive axiom reports were checked, containing only:

```text
propext
Classical.choice
Quot.sound
```

The endpoint concerns actual finite subsets of `EuclideanSpace ℝ (Fin 2)`, Mathlib collinearity and cosphericity, positive-radius spheres containing at least three selected points, and the least possible count. The numerical expression is written independently in the audit wrapper. There is no `sorryAx`, finite-case solver-result assumption, or geometric-principle callback left in the final theorem's hypotheses.

`verification/lean/STATUS.json`, the source/patch manifests, successful raw logs, and live replay script record the exact formal scope. The optional additional `leanchecker --fresh` environment replay has its own status there and is not conflated with the successful build and axiom checks. It uses the same Lean kernel; it is not an independent kernel implementation.

The formal proof belongs to its separately credited author. Its correctness does not retrospectively validate the defective computational model or certify every sentence of this manuscript. Human review of the intended statement and its relation to the formal definitions remains relevant.

## Failure-handling checks

The supported n12 path cannot issue its complete theorem marker from a frontier-only run. Retired fixed-order engines stop as noncertifying. The three old n14 proof entry points stop with exit code 64. The full archive dispatcher requires a real Lean invocation with a successful exit and current exact success marker; it rejects missing source, failure, or marker omission. Optimized Python execution is rejected by the supported integrity/proof entrypoints.

The n14 quota process wrapper rejects `/bin/false`, timeout, unknown/malformed output, and unresolved results. This fixes process handling without claiming to repair its separate mathematical coverage gap. The n15 input reader checks file presence, parse completeness, uniqueness, index range, family size, and exact orbit counts. The actual data pass and negative controls fail.

See [`verification/audit/`](verification/audit/) for raw execution and regression records. In particular, `remaining/n14_extended.log` is expressly noncertifying despite its old printed marker.

## Packaging, documents, and publication

Two independent builds of the corrected archive were byte-identical: 14,134,351 bytes with the SHA-256 above. The final bytes passed the repository quick check, v1.0.2 compatibility audit, v1.0.3 structural/negative-control audit, nested manifests, and executable-mode checks. The formal verifier extracted from those exact bytes was actually invoked against the pinned source and validated worktree; it returned exit 0 and the live formal success marker. Its successful transcript and full validation record are in `verification/audit/packaging/`. Final packaged n12 and strict-input n15 runs are recorded in `verification/audit/final-package/`.

The manuscript and supplement retain their existing titles and paths. Their new PDFs are compiled from the corrected sources and visually inspected page by page; actual engine, page counts, and checksums are in [SOURCE_BUILD_AUDIT.md](SOURCE_BUILD_AUDIT.md). The deterministic source ZIPs and reviewed PDF bytes are identified by [ASSET_SHA256SUMS.txt](ASSET_SHA256SUMS.txt).

The publication workflow rebuilds and authenticates the archive and source ZIPs, reruns quick/structural checks and the corrected n12 proof, publishes the new version without overwriting historical assets, then downloads the new public assets and compares every byte checksum. Its successful result is recorded separately from the mathematical audit. [PUBLICATION_STATUS.md](PUBLICATION_STATUS.md) describes that boundary.

All previous repository paths remain in place; the removed nested `__pycache__` object was a generated Python cache, not a source or proof file. Historical release tags and asset bytes retain their original values and receive a correction notice. The [predecessor release audit](verification/audit/historical/FINAL_RELEASE_AUDIT_v102.md) remains a historical document and is superseded where the errata identify proof defects.
