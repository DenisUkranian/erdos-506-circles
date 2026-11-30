# Complete-domain certificate: mathematical specification

The complete proof is in [FULL_PROOF.md](FULL_PROOF.md). Its Sections 1–4 give the exact specification for `verify_complete_domain.py`; Sections 5–6 justify the two searches in `verify_complete_terminals.py`.

The checker starts from the elementary maximum-block bound, B<=70 and b6<=4. It does not assume the inherited B>=63, B>=67, 25-profile, Gram-rank, multi-six, two-six, or B=70 classification terminals. Its counts are:

    920 raw global profiles
    -> 42 with a composition of twelve retained local rows
    -> 13 with a nonnegative restored-Melchior budget
    -> 2 with a complete tagged local composition.

The local universe has 129 rows. Its prerequisites are the precisely stated Melchior, Langer and Cuntz inputs; the 23 freshly checked rooted exclusions; and the four included elementary real-projective exclusions. It contains the realizable row (7,8,4,0). It is not the narrower compatibility table of 97 rows.

The two survivors are (24,39,0,2) at B=65 and (32,27,6,1) at B=66. The first has only 15 or 16 triple lines; the second needs 16 triple lines. They are closed by the separately replayed geometric and exact-completion terminals, with all premises and normalization arguments detailed in FULL_PROOF.md.

The scripts use exact integer or rational arithmetic. A completed run is a computer-assisted proof using the named external mathematical theorems. It is not described as a theorem whose entire proof has been translated into the Lean kernel. The independently developed Lean proof is a separate verification route.
