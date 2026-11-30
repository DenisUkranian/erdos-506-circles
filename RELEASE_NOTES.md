# Erdős Problem 506 — proof correction v1.0.3

This release corrects substantive proof defects. The numerical results are unchanged, including `f(12)=51`, `f(13)=61`, and `f(14)=73`.

## Mathematical correction

The old twelve-point proof omitted the realizable row `(7,8,4,0)` and used an unjustified fixed initial order to infer nonallowability. The corrected proof uses a full 920-profile domain, a proved restored-centre Melchior inequality, and fresh B65/B66 terminal checks. All corrected local rows and 39 degree tables are regenerated. An exact rational construction attains 51.

The old fourteen-point sigma-one routine double-counted the initial crossings. A corrected diagnostic search and an independent checker produce a positive pseudoline trace, disproving its universal negative claim. Additional root-order coverage gaps were found. These computational entry points are withdrawn from the active proof path. The witness is not asserted to be straight-line realizable and is not a counterexample to the numerical result.

An independently authored Lean proof by Rafał Wrona has been compiled and checked for the full exact real-plane statement, including the literal fourteen-point lower bound 73. It supplies the formal replacement for that case. The disclosed eight-file patch changes imports only; the successful axiom audits report only Lean’s standard `propext`, `Classical.choice`, and `Quot.sound`.

## Reproducibility and preservation

- The full dispatcher requires and executes the pinned Lean proof; retained logs alone cannot certify it.
- Solver errors, unknown output, and timeouts are rejected; n15 orbit files must be present and complete.
- Mode-preserving extraction fixes the fresh critical runner.
- The manuscript and supplement explain the errors and the replacement evidence.
- Repository name, manuscript titles, source paths, and standard asset filenames are retained. Old releases and tags remain historical, with their original checksums.

Read [ERRATA.md](https://github.com/DenisUkranian/erdos-506-circles/blob/main/ERRATA.md), [reproduction instructions](https://github.com/DenisUkranian/erdos-506-circles/blob/main/REPRODUCIBILITY.md), and [the audit scope](https://github.com/DenisUkranian/erdos-506-circles/blob/main/FINAL_RELEASE_AUDIT.md).

## Canonical archive

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd  Erdos506.zip
```

The release includes `Erdos506.zip`, its checksum, the two PDFs under their existing names, both source ZIPs, `Erdos506_AUDIT_v1.0.3.zip` and its checksum, and `ASSET_SHA256SUMS.txt`. The latter lists the other eight assets.

This is a corrected public preprint with a checked independent formal proof; it is not a claim of journal peer review or an audit of every sentence and every implementation.
