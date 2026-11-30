# Status of the historical fourteen-point computation

The computational proof in this directory is **withdrawn as a complete
certificate in v1.0.3**. Its sigma-one rooted model double-counts crossings
already present in the initial permutation. The old remaining event budget
is 66, although the initial root-group reversals already contribute between
6 and 19 inversions. The strictly increasing reversals would therefore need
to reach more than the maximum 66 inversions. None of the 86 old NO outputs
can establish the claimed local nonallowability.

A corrected event budget and cyclic-root-order search produces an
independently checked positive pseudoline witness of type `(11,9,5,1,0)`.
The witness accounts for all 78 pairs of 13 projective pseudolines and has
Melchior defect one. It refutes the old universal pseudoline-NO claim;
straight-line realizability has not been established, and it is not a
counterexample to the numerical value `f(14)=73`.

Separate quota/root routines also lack justified coverage of cyclic orders.
Correcting only the event budget or only subprocess failure handling does
not repair the whole n=14 computation. The affected local exclusion is used
by later finite bounds, so conditional later success markers do not restore
a complete proof.

The corrected release uses Rafał Wrona's independently authored Lean theorem
over actual finite Euclidean point sets. The outer commands
`python3 verify.py --full --lean-source PATH` and
`python3 verify_fresh_critical.py --lean-source PATH` must complete the live
formal stage before reporting overall success. `formal/README.md` in the
outer archive supplies the source pins, attribution and reproduction details.
The formal theorem is a distinct proof; it does not validate the old code.

Existing filenames and historical implementations are preserved. These
entrypoints now stop with exit 64 and `NONCERTIFYING_N14_LEGACY`:

- `run_fast_final_n14.sh`;
- `run_extended_final_n14.sh`;
- `sigma1/verify_sigma1_coverage_and_logs.py`.

The quota scanner separately rejects failed, malformed and unresolved solver
responses. The v1.0.3 regression checker tests these operational guards, not
a complete corrected n=14 search. Other files and retained transcripts here
are historical or conditional research material. See the repository ERRATA
and audit evidence for the positive trace and exact coverage findings.
