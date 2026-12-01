# Independent n=13 replay and operational corrections

These files preserve the authenticated mathematical search sources. They add
fresh orchestration, strict input checks, and a separate statistics correction.
The full imported Lean development is not used or extracted.

## Fresh source regeneration

Keep the companion `scripts/` directory together. From a checkout or a copied
audit bundle, prepare a **new empty work directory**:

```sh
python3 scripts/prepare_fresh_n13.py \
  --archive /path/to/Erdos506.zip \
  --workdir /path/to/new-n13-work
python3 /path/to/new-n13-work/scripts/run_all_fresh.py
```

The setup authenticates the four inner B80–B83 ZIP packages by their exact
SHA-256 values, saves pristine copies, and creates separate working copies.
It accepts an outer release archive only when those inner packages have the
authenticated content. It rejects a nonempty destination.

The setup also freezes an immutable-file manifest covering sources and inputs
in the main, nested, and local-classifier directories. The runner verifies its
checksum, the pinned inner ZIP hashes, and every protected file before and
after the stages. Missing, altered, or unexpected protected files are rejected.
Generated solver output, the local solver binary, local progress records, and
Python bytecode caches have explicit exclusions; mathematical source files
and input tables do not.

The runner regenerates local degree tables and actual block families, recompiles
the original C++ engines, and runs the searches. Every case invocation is
recorded with its command, exit code, elapsed time, output hash, and coverage.
Retained result JSON is not used as evidence that a search ran. Retained family
sets are compared with the newly generated sets as an additional check.

The orchestration uses at most four heavy processes. The implementation was
exercised with Python 3.12.14, GCC 14.2.0, and a Linux environment with `bash`,
`c++`, `grep`, and `cmp` available. It requires a compiler supporting C++17 and
C++20. Do not run Python with optimization enabled: assertions are part of the
exact checkers, and the new entry points reject that mode.

The historical replay scope is B80, B81, B82, B83, the 41-row local classifier,
the inherited B80 local census, and the inherited B80 terminal cases. The B79
candidate census is also printed by the inherited census program. The old
B≤79 terminal engines are **not claimed as rerun or closed** by this bundle.
Their mathematical scope is covered separately by the new restored-centre
proof. Source replay and that mathematical proof are distinct evidence.

## Strict terminal input checks

After preparation, generate and compile separate copies of the four B81
terminal engines:

```sh
python3 patches/build_fail_closed_b81.py \
  --b81-root /path/to/new-n13-work/fresh/B81 \
  --output /path/to/new-n13-work/checked-terminals \
  --compile
```

The builder first enforces pinned SHA-256 hashes for all four original C++
sources. The original search functions are unchanged. The generated entry point checks
the complete input before calling the original entry point. It rejects missing
or empty inputs, malformed integers, incorrect field counts, out-of-range or
invalid five-block masks, excessive intersections, duplicate families,
inconsistent B81 profiles, invalid local rows, and unusable output paths. It
also rejects output paths that alias an input.

After the search, it validates sequential per-system records, exact input
coverage, final counts, survivor counts against exit code 0 or 2, and witness
completeness. It releases the captured terminal output only after those checks.
A stdout write failure also produces a nonzero exit code. Special output
devices are rejected. Input and output failures cannot become an empty
successful search.

The allowed table must have 214 distinct valid rows. This format check does not
replace authentication of the table's exact content; the full replay records
and checks the input hashes separately.

The generated directory contains `source-manifest.json` and
`input-validation.patch`. The manifest records both original and modified
source hashes. The wrappers prevent the historical misleading behavior in
which a missing family file returned exit zero with `FINAL systems=0`.

## Portable lower-family runner

`run_lower_enumeration.py` replaces the archived lower-family driver's hardcoded
`/mnt/data/.../hfirst5_enumerate` dependency with an explicit executable path:

```sh
python3 patches/run_lower_enumeration.py \
  --fresh \
  --engine /path/to/new-n13-work/results/B81/hfirst \
  --tables /path/to/new-n13-work/fresh/B81/lower \
  --output /path/to/new-n13-work/lower-replay \
  --workers 1
```

`--fresh` is required. Existing case JSON is never read. Stale family output is
removed before each invocation. Negative pair-intersection slack is excluded
by its explicit integer inequality; a process abort, timeout, or malformed
output is a failure, not an impossibility certificate. The fresh output must
contain exactly 384 k=9 systems and 35,326 k=10 systems, with full input-case
coverage. The optional `--k 9` limits this particular runner to the complete
k=9 domain for a shorter regression check.

This lower runner takes degree tables as inputs. Use the full source replay
above when degree-table regeneration is also required.

## Regression checks

After the full replay has compiled its original engines, run:

```sh
python3 patches/test_fail_closed_b81.py \
  --workdir /path/to/new-n13-work \
  --build /path/to/new-n13-work/checked-terminals \
  --output /path/to/new-n13-work/patch-validation
```

The checks compare original and checked engines on valid inputs, exercise
negative input cases, reproduce the original missing-file behavior, and rerun
the entire lower k=9 domain over deliberately stale JSON and invalid stale
family files. They also require failure from an executable that returns zero
without writing any enumeration output. These are operational regressions;
the complete fresh mathematical search is recorded separately.

The prepared-source authentication can be tested without repeating the heavy
searches:

```sh
python3 patches/test_prepared_authentication.py \
  --tools scripts \
  --archive /path/to/Erdos506.zip \
  --workdir /path/to/new-authentication-test \
  --output /path/to/authentication-results
```

This check exercises genuine manifests, modified main/nested/local sources
and tables, an unexpected added source, the orchestrator's rejection before
search preparation, and explicit rejection of Python `-O` by every supplied
helper. Its work directory must initially be absent or empty.

## Separate node-counter correction

The legacy 64-bit k=12 and k=13 terminal sources accumulate the internal clique
counter over successive independent queries and then repeatedly add that
cumulative value to `line_nodes`. This inflates that diagnostic statistic. It
does not change the search decisions, input counts, full-family counts, or
survivor counts.

`correct_node_counters.py` produces a separate one-line correction per source,
resetting `nodes` at the start of each query. It compiles both corrected sources
and compares a k=13 input having a full four-family before and after the change:

```sh
python3 patches/correct_node_counters.py \
  --workdir /path/to/new-n13-work \
  --build /path/to/new-n13-work/checked-terminals \
  --output /path/to/new-n13-work/counter-correction
```

The correction is accepted only when all decision and family counts agree,
the witness output agrees, and the corrected diagnostic count is smaller.
There is no need to repeat the whole domain solely for this statistics change.

## Interpretation

A successful run establishes that these authenticated programs actually ran
over their recorded domains and produced the stated results. It is not a Lean
formalization of their completeness or of the geometric reductions. The
separate mathematical proof and the program audits must each state their
dependencies. No numerical confidence percentage follows from a green replay.
