# Positive defect-one rooted wiring witness for the n=14 audit

This certificate refutes the old claim that all 86 selected sigma=1 root jobs
have no allowable sequence. It does not assert straight-line realizability,
and is not a counterexample to the numerical circle theorem.

The published job numbered 26 has multiplicities
`t=(11,9,5,1,0)` and root incidences `a=(4,2,0,1,0)`.
The positive cyclic parallel-group order is `(1,1,2,1,2,1,4)`.
Its initial permutation has eight inversions; the finite events have pair
budget 58, giving the required total 66 for twelve wires. There are 19 finite
reversal events. Including the line at infinity gives thirteen projective
pseudolines, every one of the 78 pairs meeting exactly once, with the stated
multiplicities and Melchior defect one.

## Fast independent certificate check

Only the Python standard library is needed:

```bash
python3 verify_positive_trace.py positive_trace.json
```

The checker reconstructs the initial permutation, checks each increasing-block
reversal and every event count, verifies the final reverse permutation, and
independently checks every projective line pair and all intersection sizes.
It does not invoke the search program.

## Optional fresh search

```bash
g++ -O3 -std=c++20 root_local12.cpp -o root_local12
./root_local12 11 9 5 1 0 4 2 0 1 0 0 > fresh_trace.json
python3 verify_positive_trace.py fresh_trace.json
```

The final zero selects unlimited search time. A supplied positive limit returns
TIME, never NO, when it expires. The source enumerates all cyclic parallel-group
orders modulo rotation and reversal, and returns YES as soon as it finds a
witness. The recorded witness was found in the seventh of nine orders.

The audit's three-worker sweep stopped after this first independently verified
YES, as instructed: two jobs completed with NO, one with YES, and 83 were
cancelled or not started. No assertion about all 86 corrected answers is made.

The published source had counted the infinity-group pair crossings twice:
once in its pre-reversed initial permutation and again in its remaining event
counts. All 86 original jobs have positive initial inversion counts, so its old
counts make YES structurally unreachable. The corrected source uses finite
counts `c=t-a` and verifies `initial_inversions+finite_pair_budget=66`.
