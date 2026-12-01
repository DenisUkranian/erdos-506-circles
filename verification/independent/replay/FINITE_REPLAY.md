# Complete finite replay supplement

The driver `run_finite_reaudit_ci.py` authenticates the immutable v1.0.3
archive and its nested base package before executing the stated checks. It
preserves the archived mathematical sources and records their hashes before
and after the run. The current driver requires **47 command stages**, exact
case inventories, successful output contracts, and the negative controls.

From the repository root, using two new, separate directories:

```bash
python3 -I -B verification/independent/replay/run_finite_reaudit_ci.py \
  --work /tmp/erdos506-finite-work \
  --output /tmp/erdos506-finite-results --repo .
```

The command needs Python 3.10+, a C++17 compiler, Bash, unzip, sha256sum,
and access to the pinned release download. Python dependencies are loaded
from the authenticated vendored Python directory. A successful receipt is scoped to
this supplement; it does not certify the separate 122 SAT cases or constitute
a complete Lean formalization.

## Lower-bound coverage added by the second 1 December audit

- **Eight points:** compile and execute the complete leave census, in addition
  to the attaining construction. Require exactly the three classes with
  counts 1260, 560 and 35, and verify their displayed four-point boundaries.
- **Eleven points:** regenerate the complete B49--B54 global-profile domain,
  with counts 3, 5, 4, 6, 8 and 10. Regenerate the ten degree sequences for
  the B51 six-five-block case; run all 32 membership systems and link the
  three surviving mask tuples to the actual named geometric terminal inputs.
  The later phase scripts and the independent M3 census still execute.
- **Fifteen points:** the immutable full-regeneration script executes the
  thirteen D0 terminals twice: once inside support regeneration and once
  through an explicit fresh terminal invocation. Validate each complete run
  separately, including zero survivors, node totals and matching deterministic
  data. Deduplicating their combined output would conceal a missing case in
  the second run and is deliberately not used.

The initial finite CI run
[46703683414](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46703683414)
failed because its driver expected thirteen total terminal rows and received
the two legitimate complete runs. Its failure is retained as an actual
failed run; changing the parser does not rewrite that historical result.

The replay also checks n=9, the n=10 non-SAT core, the n=15 support census and
strict readers, n=16, and the uniform tail. The driver itself declares the
scope of every included and excluded component in `RESULTS.json`.

## Regression controls

```bash
python3 -I -B verification/independent/replay/test_finite_terminal_protocol.py
```

These controls exercise the authentic recorded terminal outputs, missing
cases, duplicate IDs, malformed rows, positive survivors, mismatched totals,
and changed geometric terminal inputs. They complement the full execution;
passing them alone is not a replay of the mathematical searches.

## Independent n=10 metric supplement

`verify_n10_complement_common_pole.py` authenticates the canonical
`verify_erdos506_n10_complement55_exact.py` source and regenerates its regular
complementary 5+5 families. It checks nine actual maximal line families in
eight angular states each using exact arithmetic over Q(zeta_10)[r]. A set
of four-by-four minors has gcd `r*(r-1)^3*(r+1)^3` in every case, excluding
a common finite or infinite pole for positive unequal radii.

```bash
python3 -I -B verification/independent/replay/verify_n10_complement_common_pole.py \
  --source /path/to/verify_erdos506_n10_complement55_exact.py \
  --json /tmp/erdos506-common-pole-new.json
```

This optional exact check requires SymPy. It supplements the geometric link
for that branch; it does not replace the q=19 search or the 122 canonical
SAT-certificate cases.
