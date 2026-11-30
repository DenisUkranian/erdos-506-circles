# Proof ledger for n=12

The proof path has changed. The corrected local table contains the real type
`(7,8,4,0)`, and the local defect is `3*sum(d)-57`. The former fixed-initial-order
B67/B68 terminals are withdrawn and do not occur in the supported proof path.

## Independently checked inherited frontier

The precise geometric restored-centre Melchior argument and the resulting
39-table, 37,850-vector terminal certificate are documented in
[RESTORED_MELCHIOR.md](RESTORED_MELCHIOR.md). Local/degree completeness is freshly
checked; the additional high local rows are independently tested for relevance.
This establishes the full corrected 25-profile frontier, with its earlier
reduction dependency explicitly stated.

## Supported complete path

The complete mathematical proof is [FULL_PROOF.md](FULL_PROOF.md). The exact
DP specification is [COMPLETE_DOMAIN_PROOF.md](COMPLETE_DOMAIN_PROOF.md), and
[PROOF_DEPENDENCIES.md](PROOF_DEPENDENCIES.md) identifies every external theorem,
geometric lemma, computational normalization and fresh check.

`verify_complete_domain.py` derives all 920 possible aggregate profiles from
elementary carrier bounds, `B<=70`, and `b6<=4`. It uses all 129 retained
arithmetic local rows, including `(7,8,4,0)`. Exact local composition leaves
42 profiles; the restored-centre budget leaves 13; exact tagged composition
leaves only `(24,39,0,2)` at B65 and `(32,27,6,1)` at B66.

`verify_complete_terminals.py` freshly closes those two cases. B65 is handled
by the complete chord/gluing geometry and line-layer sizes. B66 is handled by
31,923 normalized five-families, eight survivors, and 74 exact completions,
every one independently checked in Python. None can contain the required
sixteen line blocks. The supported complete run passed in 124.945 seconds.

The complete route does not assume the old global B63/B64/B65/B66 frontier
reductions or the old labelled allowable-sequence exclusions. The corrected
25-profile check remains an independent regression check.

## Sharpness

`verify_upper_bound.py` checks an explicit rational twelve-point configuration
with exactly 51 proper circles. The set consists of the centre and eleven points
on the unit circle, with five antipodal pairs and one unmatched point. Each
non-antipodal boundary pair determines one distinct circle through the centre,
and the unit circle supplies the remaining circle: `1+C(11,2)-5=51`.

See [REPAIR_NOTES.md](REPAIR_NOTES.md) for the distinction between the current
proof and retained historical files.
