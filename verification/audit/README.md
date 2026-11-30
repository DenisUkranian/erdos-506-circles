# Audit evidence for the v1.0.3 correction

This directory separates evidence by its actual scope. See ../../FINAL_RELEASE_AUDIT.md and ../../ERRATA.md for the conclusions.

- `n14/`: exact model audit and a separately checked positive pseudoline trace, which refutes an old intermediate exclusion but is not asserted to be straight-line realizable.
- `remaining/`: fresh continuation logs for the unchanged finite cases; the n14 execution is expressly noncertifying.
- `operational/`: actual-data runs and negative controls for failure handling and orbit-file completeness.
- `independent/`: independent rational geometry and small encoding checks from the initial audit. Some diagnostic scripts retain their original workspace-relative input locations; their JSON/log results identify the precise limited claims checked. These are not the supported release entrypoints.
- `historical/`: the predecessor audit report, retained as a dated historical record and superseded wherever the current errata identify invalid proof steps.

The complete n12 repair has its own manifest and fresh transcript in ../n12/. The independent Lean replay and successful axiom logs are in ../lean/. The complete ten-point SAT coverage, with the initial40 AA and remaining82 cases distinguished, is in n10/.
