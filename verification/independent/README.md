<a name="independent-checks-of-individual-finite-cases"></a>

# Individual finite-case proofs and checks

| Case | Written argument | Executable check |
|---|---|---|
| $n=11$, three $B=54$ profiles | [Residues and block intersections](n11-B54-residue-proof.md) | [Residue counts](verify_n11_B54_residues.py) |
| $n=11$, seven five-point blocks at $B=54$ | [Residues and two eleven-line exclusions](n11-B54-seven-five-blocks-proof.md) | [50 rooted instances](verify_n11_B54_seven_five_blocks.py) |
| $n=13$ | [Restored-centre proof](n13-restored-centre-proof.md) | [Profiles and intersections](verify_n13_restored_centre.py) |
| $n=14$ | [Restored-centre proof](n14-restored-centre-proof.md) | [Incidence identity](verify_n14_restored_centre.py) |
| $n=15$ | [Restored-centre proof](n15-restored-centre-proof.md) | [Incidence identity](verify_n15_restored_centre.py) |

The eleven-point notes cover four terminal profiles. The full eleven-point argument also uses the profile and membership census and the other terminals. Each of the thirteen-, fourteen- and fifteen-point notes gives the geometric lower bound and an attaining configuration. For thirteen points the proof uses Cuntz’s twelve-line classification. The fourteen- and fifteen-point proofs use Melchior’s and Langer’s inequalities. [Full finite replay](replay/FINITE_REPLAY.md)

## Reproduce the arithmetic

```bash
audit_dir=$(mktemp -d)
python3 verification/independent/run_checks.py --output "$audit_dir/arithmetic"
```

Python and its standard library suffice for this command. Add `--n11-seven` to compile the C++17 rooted search and run all 50 instances. Add `--lean /path/to/lean-4.30.0-linux/bin/lean` to check the [nine conditional integer theorems](RestoredCentreArithmetic.lean) and their axiom reports. Their hypotheses are justified by the written geometric arguments. [Full command and prerequisites](../../REPRODUCIBILITY.md#individual-cases-and-lean-arithmetic)

<a name="fresh-finite-search-replays-and-strict-readers"></a>

## Other finite checks

- [Ten-point SAT and eleven-point support replay](replay/CERTIFIED_REPLAY.md)
- [Fifteen-point support census](replay/N15_D0_CENSUS.md) and [strict input readers](overrides/n15/README.md)
- [Finite driver, coverage and regression controls](replay/FINITE_REPLAY.md)

<a name="relationship-to-the-frozen-release"></a>

[Version-specific checks and supplementary thirteen-point enumerations](../../history/README.md#replaying-an-earlier-version)
