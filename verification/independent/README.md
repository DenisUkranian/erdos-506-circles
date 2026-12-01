# Independent checks of individual finite cases

This directory records the replacement arguments checked on 1 December 2026.
It contains no imported Wrona development. The historical external replay in
`../lean/` is a separate, optional comparison and is not an input to these checks.

| Case | Mathematical argument | Arithmetic check |
|---|---|---|
| `n=11`, three `B=54` profiles | [Residues and block intersections](n11-B54-residue-proof.md) | `verify_n11_B54_residues.py` |
| `n=11`, seven-five-block `B=54` profile | [Residues and two general line exclusions](n11-B54-seven-five-blocks-proof.md) | `verify_n11_B54_seven_five_blocks.py` |
| `n=13` | [Complete restored-centre proof](n13-restored-centre-proof.md) | `verify_n13_restored_centre.py` |
| `n=14` | [Complete restored-centre proof](n14-restored-centre-proof.md) | `verify_n14_restored_centre.py` |
| `n=15` | [Complete restored-centre proof](n15-restored-centre-proof.md) | `verify_n15_restored_centre.py` |

The eleven-point entries cover the four stated profiles, not the whole eleven-point
theorem. The thirteen-, fourteen- and fifteen-point documents include the geometric
reduction, lower bound, and attaining construction. Each names its external
mathematical inputs. The thirteen-point proof uses the twelve-line part of Cuntz's
classification; the fourteen- and fifteen-point proofs need Melchior and Langer
but no finite classification or archived search.

## Reproduce the arithmetic

Python 3 and its standard library suffice:

```bash
python3 verification/independent/run_checks.py --output /tmp/erdos506-independent
```

To check the arithmetic proof terms as well, supply Lean 4.30.0:

```bash
python3 verification/independent/run_checks.py \
  --lean /path/to/lean-4.30.0-linux/bin/lean \
  --n11-seven \
  --output /tmp/erdos506-independent
```

The optional `--n11-seven` switch also requires a C++17 compiler. It freshly
replays all fifty rooted jobs for two general eleven-line exclusions using the
authenticated corrected source in `../n12/local/root_allowable.cpp`. It assumes
neither the twelve-point theorem nor a retained negative search log.

`RestoredCentreArithmetic.lean` imports only `Lean.Elab.Tactic.Omega`, distributed
with Lean. Mathlib, an external repository, and the removed full formalization are
not required. The checker compiles the file with warnings treated as errors and
examines all nine transitive axiom reports. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted; no `sorryAx` or extra axiom is accepted.

The Lean theorems prove **integer consequences under explicitly stated
hypotheses**. They do not formalize Euclidean inversion, prove Melchior or Langer,
or establish Cuntz's classification. A successful run is therefore not a claim
that the whole geometric theorem has been formalized in this directory.

## Relationship to the frozen release

These arguments and fresh audit records supplement the immutable `v1.0.3`
release. They do not change its ZIP, PDF, source-ZIP checksums, or historical
search logs. In particular, the new fourteen-point argument does not validate
the withdrawn root-crossing or quota searches. The new thirteen-point proof does
not require the old `B<=79` chain or the `B=80,...,83` searches, which remain useful
separate computational checks.

## Fresh finite-search replays and strict readers

The [portable n10/n11 replay guide](replay/CERTIFIED_REPLAY.md) supplies the
canonical 122-case SAT sweep with DRAT and LRAT certificate checks, the
geometric packet derivations, and independent regeneration of the seven
eleven-point M3 supports. The [n15 D0 census supplement](replay/N15_D0_CENSUS.md)
regenerates all fourteen support orbits and all 1,080 labelled five-families,
then checks their thirteen representative orbits independently of old logs.
The [n15 strict-reader overrides](overrides/n15/README.md)
repair missing-input and positive-survivor exit behavior without modifying the
frozen source archive. The [complete n13 fresh-replay package](../audit/2026-12-01/n13/N13_FRESH_AUDIT.md)
contains portable authenticated preparation, actual B80--B83 and local searches,
strict B81 input/output wrappers, source manifests and the full evidence archive.
Its [reproduction guide](../audit/2026-12-01/n13/patches/README.md) gives the commands;
run its relative `scripts/` and `patches/` commands from that n13 package directory.
The dated [project audit](../audit/2026-12-01/README.md)
records completed computations and the exact boundaries of each result.

The [complete finite replay supplement](replay/FINITE_REPLAY.md) additionally
executes the eight-point lower-bound leave census, the eleven-point global
frontier and 32-system membership reduction, and validates both full
thirteen-terminal executions in the fifteen-point regeneration. It also
documents the independent exact common-pole check for the complementary
ten-point metric branch.
