# Fresh regeneration with the preserved entry points

Run `./run_full.sh --regenerate`. The command compiles only the current local
rooted solver, repeats all 120 classifications, regenerates the 39 corrected
degree tables for comparison, proves the relevance of the 97-row frontier
domain, and checks every restored-Melchior terminal inequality. The default
complete path additionally requires the complete-domain arithmetic proof and
fresh validation of its two surviving geometric terminals. It also checks the
51-circle upper-bound construction with rational coordinates.

Every current phase has a saved log, return code and elapsed time under
`verification_runs/`. A failed or missing phase prevents the complete marker.
The partial option `--frontier-only` has a different success marker and explicitly
retains the earlier reduction to 25 profiles as a dependency.

The former long block-packing and fixed-wire-order sweeps are not required by
the repaired proof. Their old transcript files are historical, noncertifying
records. None is read to establish a current negative result. The false B68/r2
universal nonallowability claim must not be inferred from a historical log.

This is an exact computer-assisted proof workflow with explicit mathematical
lemmas. It does not claim that the C++/Python computations or geometric lemmas
are checked by the Lean kernel.
