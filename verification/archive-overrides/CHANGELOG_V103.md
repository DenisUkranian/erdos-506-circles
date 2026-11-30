# Mathematical and verification corrections in v1.0.3

## Repaired twelve-point proof

The predecessor local table omitted the realizable type `(7,8,4,0)`, and its
fixed-initial-order engines made invalid universal nonallowability claims.
The replacement uses the restored-centre Melchior inequality, a complete
920-profile domain reduction, and two freshly checked terminals. It also
regenerates and excludes all 37,850 vectors of the corrected historical
frontier. The upper-bound construction is checked exactly; `f(12)=51` is
unchanged. Legacy numeric filenames are retained and their corrected counts
are documented in the n12 package.

## Withdrawn fourteen-point computation and independent formal replacement

The old sigma-one rooted model included crossings already present in its
initial permutation in the remaining event budget. Every old NO search was
therefore unable to reach its target. A corrected budget and cyclic-order
search produced an independently checked positive pseudoline trace.
Separate rooted quota routines also omitted cyclic orders. The old n=14
computational certificate is withdrawn, and its fast/extended runners and
sigma-one retained-log checker terminate with exit 64.

The full and fresh-critical dispatchers now require a live reproduction of
Rafał Wrona's separately authored Lean theorem over real Euclidean point
sets. Its source commit, dependency pins, explicit import-only patch,
unchanged proof-body checks, statement wrappers, axiom audit, and license are
provided in `formal/`. `--lean-source` is required; optional
`--lean-work-dir` permits validated isolated-worktree reuse. `--lean-fresh`
adds a kernel environment replay. A retained formal log does not satisfy the
live formal-stage requirement. The value `f(14)=73` is unchanged, but its
proof route is explicitly different.

## Failure handling and reproducibility

The historical n=14 quota scanner rejects unsuccessful, timed-out,
unrecognized, and unresolved solver responses. This operational correction
does not repair its mathematical cyclic-order gap or make it a current
complete proof. `verify_v103.py` checks that `/bin/false` is rejected and that
all three retired n=14 global/log entrypoints exit 64.

The n=15 orbit reader now checks required files, strict decimal IDs, cardinality,
range, duplicate rows/IDs, and exact orbit counts `1,2,1,9` (13 total). Missing
or truncated input can no longer produce a vacuous successful terminal audit.
Valid canonical input and the mathematical search are unchanged; negative
controls are included in `verify_v103.py`.

Fresh critical extraction now preserves nested shell executable modes. The
complete n12 FINAL_AUDIT is copied to `audits/n12.log`. The v1.0.3 regression
checker also checks formal bundle presence and rejection of full verification
without the required source.

Existing names and internal archive roots are retained. Historical manifests,
source implementations, releases and checksums remain provenance records;
active manifests are regenerated for the corrected bundle. Historical run
markers are explicitly distinguished from current proof inputs.
