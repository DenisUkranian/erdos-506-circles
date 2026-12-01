# Fresh n=10 CI certificate audit

**PASSED: 122 unique canonical cases, 61 AA and 61 AB.**

Every selected case has a regenerated canonical CNF, native UNSAT, successful DRAT core validation, successful DRAT-to-LRAT validation, and exact CakeML acceptance with empty stderr. All fourteen controls passed in every selected group. Source, binary, command, log, CNF and packaged-file identities were independently checked.

Source commit: ba31c66fdf6478f9bfffef8c363429e77dd90cbb.

Workflow run: 46702530753.

Bundle SHA-256: 36904dcf1f9e8badd5748afddd42ac4c2ec23cab593fed6385ee0345c658ffce.

RESULTS.json records all indexed attempt histories and the highest fully validated successful attempt selected per group. Failed and incomplete attempts retain their actual status. Large excluded or removed proofs are not distributed; included compressed samples were also checked against their decoded hashes and sizes.

This validates the finite CNF evidence layer. It does not formalize the geometric translation or the entire theorem in Lean. The released CakeML assembly was assembled from its pinned distribution; the upstream HOL4/CakeML development was not rebuilt here.
