# Fresh n=15 h6/D0 five-family census

The retained D0 terminal checks use thirteen representative five-families.
`run_n15_d0_census.py` regenerates the missing upstream census and checks
that those thirteen representatives cover every generated family.
It uses explicit input and output paths, Python's standard library, and a
C++17 compiler. It does not use a historical census log as evidence.

## Reproduction

Keep `run_n15_d0_census.py` and `regenerate_n15_d0_fives.cpp` together.
Point `--package` to the extracted original
`n=15/01_COMPLETE_WORKING_PACKAGE/recovered_m6_full_independent` directory.
Choose a new output directory:

```sh
python3 run_n15_d0_census.py \
  --package /path/to/recovered_m6_full_independent \
  --output /tmp/n15-d0-census-new
```

Expected final line:

```text
N15_D0_CENSUS_SUPPLEMENT=PASSED supports=14 labelled_families=1080 orbits=13
```

The script rejects an existing output directory, Python optimization, a
changed canonical support generator, or a changed independent five-family
generator. It compiles both C++ programs into its new output directory.
The released package is read only.

## What is regenerated

First the canonical support generator searches the six retained h6/D0
degree profiles. Their fresh support counts are `0,1,1,5,1,6`, giving
fourteen support orbits. All six generated binary files, including the
legitimate empty file, are checked against their expected byte hashes.

For each of these fourteen supports, the independent C++ search constructs
every allowable five-block, enforces pairwise intersection at most two,
and enforces the pointwise capacities

\[
7d_5(p)+12d_6(p)\le88.
\]

It first computes a capacity-constrained clique maximum below 24.
The constraints are hereditary, so the failed target-24 search excludes
every larger family as well. It then checks every possible target
\(t\ge12\), with the residue condition

\[
\sum_p (1-d_5(p)\bmod3)\le t-12,
\]

where each residue lies in \(\{0,1,2\}\). Thirteen supports have no
residue-feasible family. The remaining cube support has 221 allowable
five-blocks and the following complete labelled census:

| Five-family size | Labelled families | Support-automorphism orbits |
|---|---:|---:|
| 12 | 0 | 0 |
| 13 | 0 | 0 |
| 14 | 768 | 9 |
| 15 | 96 | 1 |
| 16 | 192 | 2 |
| 17 | 24 | 1 |
| 18 | 0 | 0 |
| 19 | 0 | 0 |

The Python checker independently constructs all 48 carrier permutations
preserving the cube support and all 384 induced point automorphisms.
It verifies that the freshly generated 1,080 families agree with the
retained labelled census, that the thirteen archived representative orbits
are pairwise disjoint, and that their union is exactly the fresh census.
Every family is also checked directly for block compatibility, pointwise
capacities, and the residue inequality.

The status file records the source, generated-data and archived-data
hashes; every subprocess command, exit code and log hash; all support and
target counts; and the orbit sizes. The source hashes are:

- Canonical `enumerate_h6_D0_design_orbits.cpp`:
  `5d08f3dbcdff97885e73b317edbf1f0bc66e134c0532b85d07d0aee805b9d10e`.
- Independent `regenerate_n15_d0_fives.cpp`:
  `657ada987c549e0d8814fd1c49aad1435ea6797326d60d9a45073d2d1fa37e74`.

## Scope

This supplement verifies the upstream census for the six canonical D0
degree profiles. The mathematical reduction to those profiles is a
separate part of the retained model. The subsequent four-block and line
searches are also separate: the supplement reports
`terminal_searches=NOT_RUN_BY_THIS_CENSUS_SUPPLEMENT`.

The fresh audit additionally ran the existing
`verify_h6_D0_all_five_orbit_terminals.cpp` on all thirteen representatives,
and the separate t=17 terminal. Neither the census supplement nor the
terminal replay should be described as a Lean kernel proof of the complete
n=15 geometry.
