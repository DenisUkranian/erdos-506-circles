# Correction to the n=10 certificate-checking protocol

## Defect and reproducer

On 1 December 2026 the audit reproduced false acceptance of invalid proofs by the unmodified C LRAT checker from [drat-trim commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). The affected executable SHA-256 was `d7cd7749065f01c1acba7d29290a038eca6e4a194acf50e14c05fbbb24f74a67`.

This is a substantive defect in the additional certificate-checking layer. Earlier `c VERIFIED` outputs from that executable are historical observations, **not sufficient independent LRAT verification**. The earlier positive and negative controls missed the failure.

The following DIMACS formula is satisfiable: setting variable 1 to true satisfies both clauses.

```text
p cnf 1 2
1 0
1 0
```

Nevertheless, the original checker returned code 0 and `c VERIFIED`, without a warning, for this invalid LRAT proof:

```text
3 0 1 0
```

The zero-hint variant `3 0 0` is also falsely accepted. A separate state-update defect is exposed by:

```text
3 1 0 1 -2 0
4 0 1 0
```

The first defect lets an empty clause reach a vacuous RAT test without deriving a contradiction. The second concerns assignment timestamps after an early conflict followed by RAT hints. Fixing only the first condition is insufficient. The native solver correctly reported SAT on this formula, and the separate DRAT checker rejected the fabricated DRAT proof `0`. These exact observations and the replacement-checker controls are summarized in [the observation record](evidence/lrat-checker-control-observations.json). The record is an observation summary, not a substitute for complete raw execution logs.

## Consequences

Every previously accepted canonical n=10 case also had a separate successful DRAT-trim check against the same generated CNF. Those DRAT observations remain evidence; they do not rescue the claim of a reliable independent LRAT barrier. This diagnosis did not find a satisfying assignment to a canonical project CNF. The tiny counterexample tests the checker, not the geometric theorem.

Final completion now requires **all 61 AA and all 61 AB canonical cases** to have authenticated native UNSAT and DRAT evidence plus a successful check by the replacement checker below. Existing proofs must be checked again. Where the previous storage policy removed a large proof, a new proof must be generated for the byte-identical canonical CNF. Solver seeds and proof encodings may differ; the formula may not.

Failed, interrupted and superseded attempts retain their actual status. No earlier log is relabelled as a new successful check. The corrected n=12 replay, regenerated n=13 searches, standalone arithmetic Lean proofs and written geometric arguments do not use this C LRAT checker; their separate results are not withdrawn by this defect.

## Replacement checker

The required replacement is the official [CakeML cake_lpr release at commit 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2). Its supplied x86-64 assembly, wrapper and Makefile passed the released SHA-256 checks. A local build produced binary SHA-256 `688e465d65451c089fb6509785b4e929e8725d81e3cb1d689b3ec5c600f96ea9`.

Seven positive and ten negative interface controls passed. The negatives included all three false proofs above, a proof checked against the wrong CNF, incomplete and malformed proofs, and missing files. Text, binary and streamed input worked. Native CaDiCaL gzip output in both text and binary encoding was also checked successfully. These bounded controls establish observed behavior; they do not certify any of the 122 canonical project cases.

**Exit status alone is insufficient.** This cake_lpr release returns zero even when it rejects a proof and prints a diagnostic on stderr. A successful check must therefore require return code 0, the exact stdout line `s VERIFIED UNSAT`, and empty stderr. Compressed proofs also require complete decompression and integrity checking. Missing files, truncated input, memory exhaustion and rejection diagnostics must never count as success.

The release identifies HOL4 revision `9783a49979c94c401ff8c0e51b2eefae7ea95ae3` and CakeML revision `665f9b21712ad093e10a404ccc2f78e64a34aeef`. The audit assembled the supplied checked assembly; it did **not** rebuild the complete HOL4/CakeML proof development. The formal assurance has the upstream machine, FFI and system-model boundary and depends on the HOL4 proof kernel. See the [official checker overview](https://cakeml.org/checkers.html) and [pinned proof development](https://github.com/CakeML/cakeml/tree/665f9b21712ad093e10a404ccc2f78e64a34aeef/examples/lpr_checker). Local C repairs are diagnostic artifacts only, not the new trust basis.

Checking certificates establishes unsatisfiability of the generated formulas. The geometric reduction and completeness of the finite case split remain separate mathematical obligations.

## Execution status

The local environment became unavailable before a complete replacement canonical sweep was observed. That interrupted local attempt is not counted as a completed 122-case result.

The subsequent [fresh remote replay](n10-cake-ci/46702530753-1/REPORT.md) completed **all 122 unique canonical cases: 61 AA and 61 AB**. The independent aggregate validator authenticated the exact case union, canonical CNFs, source and binary identities, actual stdout/stderr, command chains and evidence inventories. All selected cases passed native UNSAT, two DRAT stages and the replacement CakeML check. Every selected group also passed all fourteen positive/negative tool controls.

The preparation used source commit `ba31c66fdf6478f9bfffef8c363429e77dd90cbb`. Earlier CI preparation failures concerned nested-archive extraction and ordinary DRAT carriage-return parsing; both occurred before a canonical sweep and remain failed attempts. The exact CakeML stdout/empty-stderr requirement was not relaxed. The [final inventory](RESULTS.json) preserves attempt identities and their actual outcomes.

The separate [initial finite supplement](finite-ci/46705885601-1/REPORT.md) completed all 42 required command stages. Its first run stopped because the new collector incorrectly expected one terminal-output block instead of the two emitted by the frozen dispatcher. The [expanded 47-stage replay](finite-ci/46710284268-1/REPORT.md) added the previously omitted lower-bound prerequisites and strengthened validation of both complete terminal runs; all stages and additional checks passed. The earlier failed run retains FAILED status.

The [repository-wide follow-up](full-recheck/README.md) independently reproduced the old checker defect, rechecked two actual canonical proofs, and exercised semantic aggregate-rejection controls. Its [status record](full-recheck/STATUS.json) preserves the previous partial checkpoint and now links the separately authenticated full 122-case result.

The [main audit record](README.md) now links the completed evidence and its limits. The corrected n12 replay, fresh n13 searches, standalone arithmetic Lean proofs and manuscript records remain separate. Historical release assets, names, tags, links, original checker identities and previous logs are preserved.
