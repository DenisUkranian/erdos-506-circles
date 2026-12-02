# Portable replay of the independent n=10 and n=11 checks

These tools operate on an extracted, authenticated project package. They do
not import the removed full formalization or change the frozen release archive.
The finite computations remain separate from the mathematical reductions that
justify their finite domains.

The [metric-packet proof note](N10_METRIC_CUTS.md) gives elementary derivations
of the canonical geometric cuts used by the ten-point CNF generator. Checking
these premises is distinct from validating the resulting SAT certificates.
The [case-coverage note](N10_CASE_COVERAGE.md) proves why the arithmetic and
symmetry splits exhaust the required AA/AB branches, including why no BB sweep
is required. Its finite arithmetic and graph census can be checked separately:

```bash
python3 -I -B verify_n10_case_coverage.py \
  --package /absolute/path/to/n=10/01_COMPLETE_WORKING_PACKAGE \
  --json ./n10-case-coverage.json
```

## n=10: all 122 canonical SAT cases with checked certificates

`run_n10_certified.py` needs Python 3 on a POSIX system with `fcntl`, a native
CaDiCaL executable, DRAT-trim, and the official pinned CakeML `cake_lpr`
checker. The existing `--lrat-check` option name is retained; its argument must
now point to `cake_lpr`. It regenerates every DIMACS input with the
original canonical generator: 61 AA ordinary-pair cases and 61 AB cases.
For each case, success requires all of the following:

1. The canonical generator exits successfully.
2. CaDiCaL returns exit 20 and `s UNSATISFIABLE`.
3. DRAT-trim validates the proof and produces an LRAT certificate.
4. CakeML validates that certificate against the same complete original CNF:
   return code 0, stdout exactly `s VERIFIED UNSAT` followed by one newline,
   and completely empty stderr.

**Exit code zero alone is insufficient.** This CakeML release also returns zero
when it rejects a proof and reports a diagnostic on stderr. The runner requires
the complete positive contract above. Missing success output, extra stdout,
any stderr output, resource exhaustion and interrupted checks fail the gate.

Fourteen sequential controls run before any canonical case. They include native
SAT/UNSAT, valid DRAT and LRAT paths, trim-first conversion, and fabricated SAT
proof rejection. The three additional regression proofs are `3 0 1 0`, `3 0 0`,
and the two-step sequence `3 1 0 1 -2 0` then `4 0 1 0`, each against two copies
of the satisfiable unit clause 1. Negative CakeML controls require zero exit,
empty stdout and a recognized rejection diagnostic without a success marker.

The former C `lrat-check` falsely accepted these examples and is no longer the
final checker. Its old success messages are not relabelled as having passed
CakeML. See the [diagnosis and consequences](../../audit/2026-12-01/LRAT_CHECKER_CORRECTION.md).
The positive CakeML preflight also rejects that old binary before canonical
work starts. Tool paths, hashes, commands, return codes, timings and separate
stdout/stderr logs are recorded. Ordinary solver/DRAT status lines use universal
line boundaries, including DRAT-trim's carriage-return progress prefix. The
CakeML positive contract continues to compare the original stdout bytes exactly.

### Build the reference native tools

The reference builds use the following official source repositories and
immutable commits:

| Tool | Official source | Commit |
|---|---|---|
| CaDiCaL 2.1.3 | <https://github.com/arminbiere/cadical> | `f13d74439a5b5c963ac5b02d05ce93a8098018b8` |
| DRAT-trim, for DRAT validation and LRAT conversion | <https://github.com/marijnheule/drat-trim> | `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` |
| CakeML `cake_lpr`, final LRAT checker | <https://github.com/tanyongkiam/cake_lpr> | `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2` |

On GNU/Linux with GCC/G++ and make, run these commands from a working
directory outside the frozen package:

```bash
git clone https://github.com/arminbiere/cadical.git cadical
git -C cadical checkout --detach f13d74439a5b5c963ac5b02d05ce93a8098018b8
cd cadical
./configure
make -j2
cd ..

git clone https://github.com/marijnheule/drat-trim.git drat-trim
git -C drat-trim checkout --detach 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
gcc -D_DEFAULT_SOURCE -std=c99 -O2 drat-trim/drat-trim.c -o drat-trim/drat-trim
git clone https://github.com/tanyongkiam/cake_lpr.git cake-lpr
git -C cake-lpr checkout --detach 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2
cd cake-lpr
sha256sum -c cake_lpr.sha256
make
cd ..
```

`_DEFAULT_SOURCE` exposes the POSIX `getc_unlocked` declaration with current
GCC headers. No upstream C/C++ source modification is needed. The replay
records the supplied binary hashes; its build-reference metadata is a recipe,
not an automatic verification of how a supplied executable was compiled.

### Run the complete sweep

Replace the package path below with the extracted
`n=10/01_COMPLETE_WORKING_PACKAGE` directory. Run from the directory containing
this replay script, or replace the script name with its absolute path.

```bash
python3 -I -B run_n10_certified.py \
  --package /absolute/path/to/n=10/01_COMPLETE_WORKING_PACKAGE \
  --cadical ./cadical/build/cadical \
  --drat-trim ./drat-trim/drat-trim \
  --lrat-check ./cake-lpr/cake_lpr \
  --output ./n10-certified-new \
  --jobs 2 --trim-first
```

The output directory must not already exist. A complete successful run emits
`N10_CERTIFIED_FULL_122=PASSED checked=122`; its JSON scope is `full_122`.
Do not run Python with `-O`, `-OO`, or `PYTHONOPTIMIZE`.

`--trim-first` adds a checked intermediate DRAT proof. The original proof is
first verified and reduced with `drat-trim -l core.drat -C`; that reduced proof
is verified again while producing LRAT. The separate LRAT checker still checks
against the **complete original CNF**. Both DRAT passes and the LRAT pass must
succeed. This reduces the memory needed for LRAT generation in difficult cases;
it does not guarantee a fixed memory bound. Omitting the option uses the direct
DRAT-to-LRAT route. Fourteen small tool controls test both routes and reject
fabricated proofs before any case is counted.

The runner defaults to a 512 MiB CakeML heap and 128 MiB stack. Options
`--cake-heap-mib` and `--cake-stack-mib` pass the corresponding `--CML_HEAP_SIZE`
and `--CML_STACK_SIZE` flags. The CI replay uses 1024/128 MiB. Memory exhaustion
is a failed check, never a successful certificate.

The optional `--seed 1` changes CaDiCaL's search order, leaving the canonical
CNF unchanged; the exact option is recorded. Omit it to preserve the solver's
default. Certificate checks are serialized within a run. When running several
separate output directories concurrently, give them the same absolute
`--proof-lock /absolute/path/n10-proof-check.lock` to serialize their checks
as well. Solving can still proceed concurrently.

The three canonical Python source hashes are mandatory and checked before
they are imported or executed, then checked again after the sweep:

| Canonical input | SHA-256 |
|---|---|
| `generate_erdos506_n10_max5_circle_cnf.py` | `d79345f50626befa9d491e60ccb25c281891846151c12859669946dfa4992ec2` |
| `verify_erdos506_n10_max5_circle_AA_exact.py` | `1fa2e528a88e65088118ff9a1e171ddd1543e55bf431c2ab797313bc4ee59604` |
| `verify_erdos506_n10_max5_circle_AB_exact.py` | `7ef4a631a11a1bcab406c56919456ba2290cf6d4e18ad2b57bcd2436a9714c43` |

### Explicit partial replay

Add `--case AA_n5_1_b4_24` to replay one named case. Repeat `--case` for a
larger explicit subset. Such a run always has JSON scope
`partial_explicit_cases` and emits `N10_CERTIFIED_PARTIAL`, even if the user
explicitly lists all 122 cases. It cannot produce the complete-sweep marker.

### Evidence and storage

`status.json` records the actual scope and every case. Each case directory
contains the freshly generated CNF, the generator/solver/checker stdout logs,
separate stderr logs, and `result.json`. Both streams have recorded hashes. Accepted DRAT traces are removed after all required checks and
hash/size recording. With `--trim-first`, the intermediate DRAT hash and size
are recorded as well. LRAT certificates are compressed reproducibly; samples up to
20 MiB compressed are retained, and larger ones are removed with explicit
retention metadata. Their exact case IDs and all generation/check commands
remain available for regeneration into a new output directory.

Proof work directories live inside each case's output directory, so put
`--output` on a disk with sufficient free space. They are preserved when a
case fails; a failed or interrupted attempt is not a certificate. Cleanup takes
place only after all required checks and proof-hash recording succeed. Large
cases can require substantial time, RAM and disk space. The dated audit records
the earlier runner's two interrupted checks and the loss of one temporary trace;
this revised retention policy prevents that automatic cleanup on a failed check.

Certificate validation establishes that the generated CNFs are unsatisfiable.
The mathematical argument linking the geometric problem to these exhaustive
CNF cases must still be checked separately. These native computations are
not Lean kernel proofs.

The CakeML release identifies HOL4 revision
`9783a49979c94c401ff8c0e51b2eefae7ea95ae3` and CakeML revision
`665f9b21712ad093e10a404ccc2f78e64a34aeef`. This build checks the released
assembly and wrapper checksums, then assembles and links them. It does not
rebuild the complete HOL4/CakeML proof development. The formal assurance has
the upstream machine/FFI boundary; assembler, linker, operating environment
and hardware remain execution assumptions. The checker does not formalize
the geometric reduction or the canonical generator.

### Fresh CI replay

The `n10-certificates.yml` workflow builds the pinned tools once and sends an
authenticated same-run bundle to twelve groups. Every group regenerates its
canonical CNFs, repeats the fourteen controls, and performs native UNSAT,
DRAT and CakeML checks. The three largest known cases are placed in separate
groups. No historical case output is a substitute for this execution.

`merge_n10_ci.py` independently imports the pinned schedules and validates
exact 61+61 coverage, source and binary identities, generated CNF hashes,
ordered proof stages, command links, and actual stdout/stderr bytes. Successful
jobs alone do not establish the full result. Failed attempts remain separately
recorded. Complete validated evidence is published on a new review branch;
this does not automatically mark the whole project audit complete.

CI artifacts contain all JSON, logs and canonical CNFs. The packer allows canonical proof samples for two named IDs up to 2 MiB. In run 46702530753 neither met that filter. The runner had kept 57 temporary samples, all listed as excluded in the group indices. Two real samples from an earlier run are available in the [sample archive](../../audit/2026-12-01/finite/n10_certificate_samples.tar.gz). Large traces are explicitly excluded with hashes and sizes.
Failure retention in a runner's temporary disk is not a claim that every large
failed trace is distributed. Archive metadata and the dated audit state the
actual retained scope.

## n=11 M3: regenerate all seven supports

`regenerate_n11_m3_supports.py` independently enumerates all Venn-region
possibilities for three 5-subsets of an eleven-point set with pair
intersections at most two. It obtains 15 labelled block systems up to point
relabelling and seven orbits under permutations of the three block labels.
It checks exact equality with `M3_dual_orbits.txt`, including absence of
omissions or duplicate orbits.

```bash
python3 -I -B regenerate_n11_m3_supports.py \
  /absolute/path/to/n=11/01_COMPLETE_WORKING_PACKAGE/02_B54_B55 \
  --json ./n11-m3-census.json
```

This has scope `census_only`. Its terminal coverage status is
`NOT_REQUESTED`. To link those seven supports to an already completed fresh
phase-2 terminal log, add:

```text
--terminal-log /absolute/path/to/n11_phase_2_B54_B55.log
```

The resulting scope is `census_and_terminal_links`. The script verifies the
presence of each ordinary/private/common-deficit terminal result and records
the log's hash; it does not rerun those terminal searches. Census and terminal
coverage statuses are reported separately. The script rejects optimized
Python because its exhaustive checks use assertions.
