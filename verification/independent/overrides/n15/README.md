# Strict input and terminal guards for two n=15 residue checkers

The two C++ files in this override directory replace only the operational
input and terminal guards in the inherited h6 D1-D3 and h7 D0-D3 residue
checkers. Their candidate generation, degree bounds, residue tests and
exhaustive clique-search predicates are unchanged.

The frozen release archive remains unchanged. These are separate override
sources intended for a fresh audit working directory.

## Contract

Each binary support record has fifteen point masks followed by one newline
byte. The overrides reject missing files, partial trailing records, incorrect
record counts, invalid mask values, noncanonical point ordering, duplicate
records, wrong six-point circle sizes, pair intersections above two, and an
incorrect total intersection defect. Empty files are accepted only for the
two genuinely empty h7 profiles with expected count zero; they still must
exist.

| Dataset | Required profile counts |
|---|---|
| h6 D1 | 1, 18, 17 |
| h6 D2 | 19, 74 |
| h6 D3 | 73 |
| h7 D0 | 0, 6, 5, 0, 4 |
| h7 D1 | 22, 6 |
| h7 D2 | 76, 8 |
| h7 D3 | 63 |

These are 202 h6 supports and 190 h7 supports. Any positive residue-survivor
count now causes a nonzero exit. The h7 checker also rejects a candidate set
larger than its checked 256-bit capacity. A successful process must print
the corresponding strict verification marker and exit zero.

## Compile and replay

Point `n15_override_dir` to the directory containing these two C++ files,
and `n15_support_dir` to the freshly generated
`n=15/01_COMPLETE_WORKING_PACKAGE/recovered_m6_full_independent` directory.

```bash
n15_override_dir=/absolute/path/to/verification/independent/overrides/n15
n15_support_dir=/absolute/path/to/recovered_m6_full_independent
n15_binary_dir="$(mktemp -d)"

g++ -O3 -std=c++17 "$n15_override_dir/check_h6_D123_five_residue.cpp" \
  -o "$n15_binary_dir/check_h6"
g++ -O3 -std=c++17 "$n15_override_dir/check_h7_D03_five_residue.cpp" \
  -o "$n15_binary_dir/check_h7"

(cd "$n15_support_dir" && "$n15_binary_dir/check_h6")
(cd "$n15_support_dir" && "$n15_binary_dir/check_h7")
```

Expected final markers are:

```text
n=15 h6 D1-D3 strict residue verification: PASSED
n=15 h7 D0-D3 strict residue verification: PASSED
```

## Validation performed in this audit

Both overrides passed genuine freshly regenerated input: all 202 h6 and
190 h7 supports were checked, with zero survivors. Fourteen malformed-input
controls were rejected: missing, truncated, wrong-count, out-of-range-mask,
duplicate, bad-terminator and bad-support-shape inputs for each checker.

There is no genuine positive survivor in these fixed domains. Therefore the
positive-survivor failure branch was tested by two clearly labelled,
temporary fault-injection builds that force the search result to true. Both
failed with exit 2 through the real check-to-main error path. No fault-injection
mode is present in the production override sources.

The old missing-input success was an operational verification defect; it did
not produce a counterexample on the authenticated, freshly regenerated
mathematical inputs. These guards do not replace the mathematical argument
establishing completeness of the support enumeration.
