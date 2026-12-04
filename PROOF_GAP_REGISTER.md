# Proof-gap register — Erdős Problem 506 (4 December 2026)

This is a **scope and reproducibility register**, not a new proof or a claim that all proof obligations have been independently discharged. It complements, but does not replace, the dated audit at [verification/audit/2026-12-04/README.md](verification/audit/2026-12-04/README.md).

## Exact statement and attribution

The admissible configuration consists of **distinct** points in the real Euclidean plane, neither all collinear nor all concyclic. Count only distinct proper (non-line) circles through at least three points. These hypotheses are essential: the informal wording “not all on a circle” alone permits a collinear set and hence zero circles.

The current solo manuscript states f(8)=17 and f(n)=1+C(n-1,2)-floor((n-1)/2) for n>=9. Smaller values are attributed to prior literature. The separate all-n Lean formalization is by Rafał Wrona, and the joint short-proofs paper is by Stijn Cambie, Denis Paliy and Rafał Wrona. Neither is presented here as independent formal verification of every line of the solo manuscript.

## Historical defects (repaired or bypassed, not silently certified)

1. n=12: omitted realizable local row (7,8,4,0). The corrected proof uses the 129-row domain rather than relying on the historical incomplete table.
2. n=12: a failed fixed-initial-order allowable-sequence search does **not** exclude all label orders. Its former universal nonallowability claim is withdrawn.
3. n=14: the original sigma-one pseudoline counter double-counted initial crossings and lacked complete root-order coverage. Its old negative outputs are noncertifying. The new direct incidence proof does not use them.
4. Additional finite-driver and input-validation defects are recorded in ERRATA.md and the 1 December audits. Preserve old paths and immutable historical tags rather than rewriting history.

## Current audit boundary by component

| Component | Present evidence | What is **not** newly certified by this register |
|---|---|---|
| n=8,9 | Written finite proofs and reported finite replay | Independent human referee review of every geometric reduction |
| n=10 | 122 canonical CNFs, recorded 1 December full solver/checker replay, and 4 December regeneration/hash verification | A fresh 4 December independent replay of **all 122** LRAT proof bytes. Only two earlier retained samples were freshly checked on that date; group archives contain reports/logs, not all LRAT files |
| n=11 | Census/terminal scripts and successful reported finite replay | A separate formal proof of the geometric interpretation and all enumeration completeness claims |
| n=12 | Corrected 920→42→13→2 domain reduction, two terminal exclusions, rational attaining example; detailed dependency ledger | A newly authored end-to-end Lean formalization of the **solo** computational proof; the external Lean result verifies its own separate theorem |
| n=13 | Short restored-centre argument with two profiles and contradiction K>=10 versus K=6,7 | Fresh exhaustive replay of all historical B80–B83 searches (these are not dependencies of the current short proof) |
| n=14,15 | Independent written restored-centre/incidence contradictions (-28 and -5) and arithmetic checks | Validity of withdrawn legacy n14 exclusions or formal certification of all geometric reasoning by the small local Lean arithmetic file |
| n=16 and n>=17 | Manuscript's analytic arguments, recorded checks, and separate pinned external all-n Lean proof | A new line-by-line independent formalization of the solo manuscript |
| External Lean | Prior successful pinned Lean 4.30.0/Mathlib build, literal Euclidean wrappers and standard-axiom reports | A new full build on 4 December; the optional `leanchecker --fresh` was recorded incomplete, not successful |

## Remaining reproducibility and review obligations

- **G1 — Independent geometry check:** obtain human or mechanized review of the inversion/restored-centre identity, carrier bounds, and precise applicability of Melchior and Langer in each use.
- **G2 — n=12 trusted-base audit:** independently inspect all root-order normalization and completeness arguments for the 23 negative local rows, four extra exclusions, dynamic-programming state pruning, and B65/B66 orbit/canonicalization. A successful run of one implementation does not alone validate its modeling assumptions.
- **G3 — n=10 certificate accessibility:** for fully offline third-party verification, publish or reproducibly regenerate and verify the LRAT proof **bytes** for all 122 canonical cases with an independently checked checker. Distinguish recorded success, independently replayed proofs and mere integrity/hash checks.
- **G4 — External theorem pinning:** preserve precise editions and hypotheses for Cuntz, Melchior, Langer and the separately credited Lean development; check the bibliography against each exact used assertion.
- **G5 — Source/release coherence:** compare current `main`, dated manuscript editions, frozen v1.0.3 release, and Pages text before making claims of bit-for-bit equivalence. A new edit to `main` is not automatically included in the dated PDF or old tag.
- **G6 — Fresh environment:** repeat the external pinned Lean build and, if desired, optional fresh kernel replay, recording the exact commit, toolchain and result. The previous interrupted optional replay is not proof failure, but also not completed evidence.
- **G7 — CI interpretation:** a successful Pages build tests deployment, not mathematical correctness. Report each verification workflow separately, with exact head SHA and tested scope. Historical failing runs remain visible and need not be erased.

## Conservative claim policy

Use **proved in the manuscript**, **replayed on date/commit**, **formally proved in the separately attributed Lean project**, and **not independently checked in this audit** as distinct labels. Do not claim 99.9% certainty or a zero-error guarantee; neither follows from green CI badges. No new counterexample to the numerical formula is asserted in this register. The unresolved items concern proof coverage, reproducibility and independent confidence.

See [ERRATA.md](ERRATA.md), [REPRODUCIBILITY.md](REPRODUCIBILITY.md), [verification/n12/PROOF_DEPENDENCIES.md](verification/n12/PROOF_DEPENDENCIES.md), [verification/lean/README.md](verification/lean/README.md), and [verification/audit/2026-12-04/README.md](verification/audit/2026-12-04/README.md).
