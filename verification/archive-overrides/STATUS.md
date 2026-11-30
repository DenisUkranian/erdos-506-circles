# Status — v1.0.3

Under the Elliott–Purdy–Smith convention, the numerical target is
`f(8)=17` and `f(n)=1+C(n-1,2)-floor((n-1)/2)` for every `n>=9`.
In particular, `f(12)=51`, `f(13)=61`, and `f(14)=73`.

There are two explicitly different verification routes:

1. The repaired computer-assisted n=12 proof starts from the complete
   920-profile domain, applies the stated geometric local inputs and
   restored-centre Melchior inequality, and freshly checks both remaining
   terminals. Its independent corrected-frontier control contains 37,850
   vectors. The complete supported runner was regenerated successfully.
2. The independent formalization by Rafał Wrona proves the whole numerical
   theorem over actual finite sets of real Euclidean points. The included
   wrappers check the primitive circle-count statement, the n=12 bound and
   restored inequality, and the n=14 lower bound. The required transitive
   axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

The earlier n=14 computational certificate is **withdrawn**: its sigma-one
model has inconsistent crossing accounting, and separate rooted searches
have incomplete cyclic-order coverage. The old fast/extended runners and
sigma-one log checker now exit 64. A positive pseudoline trace disproves the
old universal nonallowability claim; straight-line realizability of that
trace has not been established. The value 73 is supplied by the distinct
formal theorem, not by those withdrawn computations.

`verify.py --full` and `verify_fresh_critical.py` require `--lean-source PATH`
(or `ERDOS506_LEAN_SOURCE`) and must execute the formal verifier successfully
in that invocation. Retained logs and the v1.0.3 structural regression checks
are evidence and packaging checks, not a substitute for that live stage.

The remaining legacy computational packages retain their documented scope,
including SAT-backend trust and some n=13 retained-output checks. Independent
human review remains valuable; no numerical probability of correctness is
claimed. Exact dependencies and reproduction limits are recorded in
`FULL_REPLAY_AUDIT.md`, `formal/README.md`, and the n12 proof ledger.
