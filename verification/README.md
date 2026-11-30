# Verification archive

Download `Erdos506.zip` from [release v1.0.3](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3) to `verification/Erdos506.zip`.

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd  Erdos506.zip
```

From the repository root, `bash verify_repository.sh` checks integrity and structure. For the full active replay, prepare the [pinned independent Lean project](lean/README.md) and run:

```bash
bash verify_repository.sh --full --lean-source /path/to/lean506-review
```

See [REPRODUCIBILITY.md](../REPRODUCIBILITY.md) for dependencies and exact scope.

The existing archive and source names are retained. The new `n12/` directory contains the corrected complete twelve-point proof. `lean/` contains the independent formal replay. `audit/` contains defect witnesses, negative controls, and coverage records. `base-overrides/` and `archive-overrides/` are reviewed inputs to the deterministic archive builder.

The old twelve-point exclusion and fourteen-point computational certificate are superseded, as explained in [ERRATA.md](../ERRATA.md). Historical files are evidence of prior versions, not active proof certificates.
