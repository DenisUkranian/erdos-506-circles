<a name="verification-archive"></a>

# Verification

Choose a check by the part of the proof you want to inspect. [Commands and prerequisites](../REPRODUCIBILITY.md) · [Theorem and case table](../README.md#proofs-by-case)

| Question | Entry point |
|---|---|
| How are the two remaining twelve-point cases excluded and the upper bound attained? | [Complete proof and runnable package](n12/README.md) |
| How are the eleven-point terminal profiles and the thirteen-, fourteen- and fifteen-point incidence bounds checked? | [Individual proofs and arithmetic checks](independent/README.md) |
| How are the eight-, nine-, ten-, eleven-, fifteen- and sixteen-point computations and the uniform bound reproduced? | [Finite replay and case coverage](independent/replay/FINITE_REPLAY.md) |
| Which ten-point instances enter SAT, and how are their proofs checked? | [Case coverage](independent/replay/N10_CASE_COVERAGE.md) · [Native SAT and certificate replay](independent/replay/CERTIFIED_REPLAY.md) |
| Which statements did Lean check? | [Local arithmetic theorems](independent/RestoredCentreArithmetic.lean) · [External Euclidean formalization](lean/README.md) |
| Where are the outputs of individual runs? | [Audit records](audit/README.md) |

The tagged archive used as input is [Erdos506.zip from v1.0.3](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip). Its expected digest is in [Erdos506.zip.sha256](Erdos506.zip.sha256). The archive builder’s inputs and instructions are listed with the [release records](../history/README.md#replaying-an-earlier-version).
