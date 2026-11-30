# Erdős 506 — n=12 proof package

Result: `f(12)=51` for twelve distinct real Euclidean points that are neither all collinear nor all concyclic.

This repair preserves the package and entry-point names. The current supported
proof uses restored-centre Melchior inequalities and exact integer enumeration.
The erroneous fixed-initial-order terminals are retired.

## Verification

```bash
./run_full.sh
./run_full.sh --regenerate
```

Both commands run the supported fresh verification path. The historical words
“quick” and “expensive” in Python filenames are retained for compatibility; they
no longer select a retained-transcript proof. Every required subprocess must
finish successfully before the complete marker can be printed. Missing stages,
malformed data, or an unclosed case are errors.

A separately scoped check of the corrected inherited 25-profile frontier is:

```bash
./run_full.sh --frontier-only
```

It emits a frontier marker, never the complete theorem marker. Its explicit
geometric lemma is in [RESTORED_MELCHIOR.md](RESTORED_MELCHIOR.md). The default command additionally checks the complete 129-row arithmetic domain,
all 920 raw global profiles, and the two surviving geometric terminals. The
complete argument is in [FULL_PROOF.md](FULL_PROOF.md), with the exact finite
specification in [COMPLETE_DOMAIN_PROOF.md](COMPLETE_DOMAIN_PROOF.md) and the
[proof dependency ledger](PROOF_DEPENDENCIES.md). It does not assume an earlier
global reduction to the 25-profile frontier.

Fresh per-phase logs and a status report are written under `verification_runs/`.
The process has no arbitrary search timeout. The supported checks run serially;
no 37,850-case block-packing sweep is necessary.

## Corrected data and legacy filenames

| Preserved filename | Actual contents |
|---|---:|
| `local/n12_candidates_118.tsv` | 120 classified candidate types |
| `local/n12_allowed96.tsv` | 97 types accepted by the local allowable-sequence solver |
| `local/n12_impossible22.tsv` | 23 types rejected by complete rooted searches |
| `degree/profiles25.tsv` | 25 inherited aggregate profiles |
| `degree/degree_tables/` | 39 tables, 37,850 degree vectors, 18 nonempty profiles |

The real local type `(7,8,4,0)` is retained. The corrected nonnegative local
defect is `3*sum(d)-57`, and its twelve-point total is `3*inc-684`.
The additionally classified type `(12,1,5,1)` is impossible in all 24 rooted
instances. The 23 rejected types require 514 rooted searches in total.

“Accepted” here means accepted by the local allowable-sequence overapproximation;
it does not assert that every abstract local type is geometrically realizable.
The complete-domain proof separately considers the other arithmetic local rows.

## Retired material

The old filenames and retained logs remain available for provenance. Legacy
fixed-order C++ entry points return exit 64 with `NONCERTIFYING_LEGACY_ENGINE`.
Old logs and status JSON files are explicitly marked historical and are never
used as current proof premises. In particular, the former claim that all 50,400
B68/r2 stars are nonallowable is withdrawn.

The compatibility Python entry points now dispatch the supported verifier.
The general block-packing C++ source remains available for diagnostics, but no
current proof depends on it.

## Upper bound

`verify_upper_bound.py` counts all circles using exact rational arithmetic for
an explicit admissible twelve-point construction. It verifies 51 proper circles
and five rich lines: eleven unit-circle points with five antipodal pairs,
together with the centre. Thus the checked construction gives the upper bound
51 independently of the lower-bound search.

## Regression checks

```bash
python3 verify_repair_regressions.py
```

These reject a local table that again omits `(7,8,4,0)` and compile/run all three
retired fixed-order entry points to ensure that none can emit a success result.
See [REPAIR_NOTES.md](REPAIR_NOTES.md) for the precise change in proof dependencies.

## Fresh validation snapshot

The supported complete command finished with exit code 0 in 124.945 seconds
in the repair environment (Python 3.12.14, GNU C++ 14.2.0). The exact reduction
is 920 raw profiles to 42 aggregate profiles, 13 nonnegative-budget profiles,
and two terminal profiles. The B65 geometric terminal and B66 census were
regenerated; the latter produced 31,923 five-families, eight surviving families,
and 74 complete block systems, all independently checked in Python.

See `FINAL_AUDIT.log` and `proof_results/REPORT.json`. The evidence files are
provided for review; future supported verification computes its own results
and does not accept these retained files as proof premises.
