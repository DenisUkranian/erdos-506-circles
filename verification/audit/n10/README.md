# Complete ten-point SAT replay coverage

All 61 AA and 61 AB cases completed with the canonical checksummed cadical-wasm backend. The unchanged generator/solver source hashes and per-case results are in status.json.

This coverage comes from two executions: the first full predecessor run completed 40 AA cases before it was deliberately interrupted; the continuation freshly executed the remaining21 AA and all61 AB cases. The first log and its recorded case list are preserved. The continuation checks that those40 names match its initial log and the canonical61-case AA domain, and that its source hashes remain unchanged through completion.

Each of the82 continuation JSON files retains the exact arguments, CNF SHA-256, solver stdout and elapsed time. All return UNSAT; no timeout or unknown result is counted. The combined final marker is N10_UNCHANGED_AA_AB_COMBINED_REPLAY=PASSED; 61 AA + 61 AB.

This is a computational SAT replay with the canonical solver, not a new independent checking of a SAT proof certificate. It is also not one uninterrupted monolithic invocation of the corrected full archive dispatcher. The separately compiled Lean proof supplies an independent mathematical route.
