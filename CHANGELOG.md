# Changelog

## 1.0.3 — substantive proof correction (30 November 2026)

- replaced the invalid twelve-point proof path with a full-domain argument and fresh terminal checks;
- restored the omitted real local row, regenerated 39 tables and 37,850 vectors;
- withdrew the flawed fourteen-point sigma-one and root-order computational certificate;
- added a reproducible check of Rafał Wrona’s independent full Lean proof and literal Euclidean statements;
- hardened solver and orbit-file failures and corrected executable-mode extraction;
- rebuilt the manuscript and supplement with explicit errata;
- preserved existing names, paths, and historical release bytes.

The mathematical values remain unchanged. The old versions’ successful execution markers did not validate the defective proof steps; see `ERRATA.md`.

## 1.0.2 — reproducibility correction

- fixed the `n=14` all-286 runner invocation;
- vendored and checksummed `cadical-wasm@0.1.2` for offline `n=10` replay;
- vendored and checksummed SymPy 1.14.0 and mpmath 1.3.0;
- made `verify.py --full` run the complete `n=10` and extended `n=14` paths;
- restored executable modes required by nested runners;
- explicitly marked the stale `n=13` WIP snapshot as historical and inactive;
- regenerated affected manifests and added v1.0.2 structural checks.

No mathematical input or claimed value changed.

## 1.0.0 — initial public verification release

- compact self-contained verification archive;
- complete working exact package for `f(12)=51`;
- complete working exact packages for the `n=13` levels `B=80,81,82,83`;
- full replay command and retained clean-audit logs;
- manuscript, citation metadata and publication disclosures.
