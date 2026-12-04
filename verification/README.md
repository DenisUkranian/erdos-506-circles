<a name="verification-archive"></a>

# Verification

The table links the proof of the lower bound for each size. [Exact result](../README.md#result) · [Commands and prerequisites](../REPRODUCIBILITY.md)

| Points | Minimum | Where the lower bound comes from |
|---|---:|---|
| 8 | 17 | Enumeration of the three possible leave types, followed by parity and incidence obstructions. [Finite-case argument](../paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Census replay](independent/replay/FINITE_REPLAY.md) |
| 9 | 25 | Block enumeration and a metric obstruction for the exceptional configuration. [Finite-case argument](../paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Replay](independent/replay/FINITE_REPLAY.md) |
| 10 | 33 | Geometric reductions and the $5+5$ and $6+4$ cases. The SAT part has 61 AA and 61 AB instances. [Case coverage](independent/replay/N10_CASE_COVERAGE.md) · [Geometric cuts](independent/replay/N10_METRIC_CUTS.md) |
| 11 | 41 | The full profile census and geometric terminal cases, including four profiles at $B=54$. [Finite-case argument](../paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Terminal proofs](independent/README.md) |
| 12 | 51 | Restored-centre inequalities reduce 920 profiles to 42, then 13, then two. Exact searches exclude both. [Full proof](n12/FULL_PROOF.md) · [Proof dependencies](n12/PROOF_DEPENDENCIES.md) |
| 13 | 61 | Melchior’s and Langer’s inequalities and Cuntz’s classification of twelve-line arrangements leave two profiles. The intersections of four six-point blocks exclude both. [Proof](independent/n13-restored-centre-proof.md) |
| 14 | 73 | A nonnegative linear combination of incidence inequalities would equal $-28$ if at most 72 circles existed. [Proof](independent/n14-restored-centre-proof.md) |
| 15 | 85 | The corresponding incidence bound gives a contradiction of $-5$ for at most 84 circles. [Proof](independent/n15-restored-centre-proof.md) |
| 16 | 99 | Weighted inversion, a bound on rich lines and the obstruction for six seven-point circles. [Finite-case argument](../paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Replay](independent/replay/FINITE_REPLAY.md) |
| $n\geq17$ | Formula above | The carrier bound and weighted inversion handle the infinite range. The proof treats 17 and 18 explicitly and uses a polynomial inequality from 19 onward. [Uniform proof](../paper/main-sections/05-the-uniform-range-n-ge17.tex) |

## Evidence and replay

- [Ten-point SAT and LRAT replay](independent/replay/CERTIFIED_REPLAY.md)
- [Local Lean arithmetic](independent/RestoredCentreArithmetic.lean) and [external Euclidean formalization](lean/README.md)
- [Recorded outputs and receipts](audit/README.md) and [reproduction scope](../PROOF_GAP_REGISTER.md)

The tagged archive used as input is [Erdos506.zip from v1.0.3](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip). Its expected digest is in [Erdos506.zip.sha256](Erdos506.zip.sha256). The archive builder’s inputs and instructions are listed with the [release records](../history/README.md#replaying-an-earlier-version).
