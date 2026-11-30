# Proof dependency ledger for the repaired n=12 route

| Obligation | Justification | Active verification |
|---|---|---|
| Exclude generalized blocks of size 7,...,11 under q<=50 | Elementary carrier-circle union/matching bound; FULL_PROOF Section 1.1 | Exact bounds 61,73,85,76,51 checked by `verify_complete_domain.py` |
| B<=70 | At most five rich lines through each point; 3L<=60 | Explicit mathematical derivation; raw-profile generator uses the bound |
| b6<=4 | Any five six-blocks give pair moment at least 24 but at most 20 | Exact integer certificate in domain checker |
| Triple and local pair partitions | Uniqueness of the generalized circle through any triple | Exact equations in both DPs and all B66 completion audits |
| sigma>=0 | Real Melchior applied after inversion | Named external theorem with noncollinearity proved in FULL_PROOF |
| Local incidence at least 52 | Langer for eleven points with at most five collinear | Named external theorem; its collinearity hypothesis is checked mathematically |
| sigma=0 row is (7,8,4,0) | Cuntz complete classification; no near-pencil because multiplicities<=5 | Exact source: arXiv:1108.3000v1, Theorem 1.1, Figure 4, Section 5 table |
| 23 other local rows impossible | All root multiplicities and cyclic group orders; exhaustive unlabeled allowable search | Fresh `local/verify_local_certificates.py` and compiled `root_allowable.cpp` |
| Four additional local geometric rows impossible | Included elementary projective/affine proofs | Fresh four finite functions from `foundation/01_B63_FOUNDATION/verify_n12_B63_terminal_B64_frontier.py` |
| All remaining local rows covered | Exhaust pair/Melchior/Langer/equality constraints and remove only proved exclusions | 155 basic rows ->129; no dependence on scoped allowed97 completeness |
| Restored-centre kappa>=0 | Apply Melchior to the inverted set with the centre restored | Full direct derivation in FULL_PROOF Section 3; independent Lean derivation also exists |
| Complete global arithmetic reduction | Exact DP over twelve local rows and all 920 raw profiles, then tagged local DP | Fresh `verify_complete_domain.py`: 920->42->13->2 |
| B65 carriers are disjoint | Sigma budget K=12 and local minima 4,1,4 | Direct proof plus fresh b5=0 carrier census at intersections 0,1,2 |
| B65 chord classification complete | All class-size tables, all perfect matchings, all S6 orbits, exact rational determinant consequences | Fresh `verify_n12_B65_geometric_terminal.py` functions |
| B65 line layers incompatible | All 36 gluings; each of twelve maximum 15-line layers has three four-point lines | Fresh layer enumeration and independent layer-size check; restored tagged DP allows only triple lines |
| B65 additional real-coordinate obstruction | Positive quartic | Original exact Sturm calculation and independent positive sum-of-squares identity; supplementary to the line-size contradiction |
| B66 all five-families covered | Canonical carrier/root choices and valid stabilizer normalization | Fresh 31,923-family C++ census; no labelled allowable test |
| B66 all completions covered | Exhaustive four-block cliques and exact local degrees | Fresh eight inputs ->74 completions |
| B66 has fewer than sixteen possible lines | Pairwise line supports meet in at most one point | Fresh C++ maximum cliques, independently rechecked on all 74 completions in Python |
| Upper bound 51 attained | Eleven circle points, five antipodal pairs, plus the centre | Direct count in FULL_PROOF Section 7; exact independent upper-bound checks in the supported runner |

## Historical results that are not proof dependencies

The repaired proof does not use the old global B63/B64/B65/B66 frontier reductions, the old Gram-rank frontier, the multi-six/two-six frontier reductions, the original allowed96 completeness claim, the original 4,479 packing replay, or the invalid fixed-order B67/B68 allowable exclusions. Selected correct source routines from the old B65/B66 packages are reused with their premises re-established and their complete relevant searches freshly run.

The corrected 97/120 local compatibility files and the 37,850-vector compatibility census remain checked. Their historical numeric filenames are retained. They are useful independent regression checks; the wider 129-row domain supplies the actual global coverage proof.
