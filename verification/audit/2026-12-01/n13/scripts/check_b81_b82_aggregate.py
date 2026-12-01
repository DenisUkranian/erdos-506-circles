"""Independent aggregate census conditional on the supplied 214-row local domain.

No geometric terminal search is performed. The bound b6 <= 4 is an input
already proved by the six-block intersection argument in the manuscript.
"""
from pathlib import Path
from math import comb
from hashlib import sha256
import argparse
import json
import time

if not __debug__:
    raise SystemExit('Optimized Python execution is unsupported')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('allowed214', type=Path,
                        help='Freshly generated four-column local multiplicity table')
    parser.add_argument('--output', type=Path,
                        help='JSON report path (default: next to this script)')
    parser.add_argument('--excluded41', type=Path,
                        help='Also check the complete 264/256/255/214 local-domain partition')
    args = parser.parse_args()
    started = time.monotonic()
    table = args.allowed214.resolve()
    rows = [tuple(map(int, line.split())) for line in table.read_text().splitlines()
            if line.strip()]
    assert len(rows) == len(set(rows)) == 214
    assert all(len(row) == 4 and min(row) >= 0 for row in rows)
    assert all(sum(comb(s - 1, 2) * row[s - 3] for s in range(3, 7)) == 66
               for row in rows)
    assert sha256(table.read_bytes()).hexdigest() == 'd57dea2fbae28776abeb2c492890d57b9c97b110d27b0ca22511884e84cb92cb'
    ledger = None
    if args.excluded41:
        basic = set()
        for d6 in range(7):
            for d5 in range(12):
                for d4 in range(23):
                    d3 = 66 - 3*d4 - 6*d5 - 10*d6
                    if d3 >= 0 and d3-d5-2*d6 >= 3 and 2*d3+3*d4+4*d5+5*d6 >= 60:
                        basic.add((d3,d4,d5,d6))
        simplicial = {(8,10,3,1), (9,7,6,0)}
        cuntz = {row for row in basic if row[0]-row[2]-2*row[3]-3 > 0 or row in simplicial}
        shnurnikov = {row for row in cuntz if 2*row[0]+3*row[1] >= 16+row[2]+5*row[3]}
        excluded = {tuple(map(int, line.split())) for line in args.excluded41.read_text().splitlines() if line.strip()}
        assert (len(basic),len(cuntz),len(shnurnikov),len(excluded)) == (264,256,255,41)
        assert cuntz-shnurnikov == {(15,1,3,3)}
        assert not (set(rows) & excluded)
        assert set(rows) | excluded == shnurnikov
        ledger = {
            'basic_pair_Melchior_Langer_rows':264,
            'Cuntz_removed':sorted(basic-cuntz),
            'after_Cuntz':256,
            'Shnurnikov_removed':[[15,1,3,3]],
            'after_Shnurnikov':255,
            'rooted_exclusions':41,
            'allowed':214,
            'disjoint_exact_partition':True,
            'excluded41_sha256':sha256(args.excluded41.read_bytes()).hexdigest(),
            'Shnurnikov_primary_statement':'arXiv:1203.1296v1, Theorem 3, printed page 11; DOI 10.1007/s00454-015-9744-4 abstract',
            'Shnurnikov_applicability':'The dual 12-line arrangement has maximum concurrency at most 5; hence t12=t11=t10=0. The nontriviality and high-pencil exclusions hold.',
            'Shnurnikov_substitution':'(t2,t3,t4,t5)=(d3,d4,d5,d6); 2d3+3d4>=16+d5+5d6; (15,1,3,3) violates 33>=34.',
        }

    profiles = []
    for b6 in range(5):
        for b5 in range(286 // 10 + 1):
            for b4 in range(286 // 4 + 1):
                b3 = 286 - 4*b4 - 10*b5 - 20*b6
                if b3 >= 0 and b3 + b4 + b5 + b6 in (81, 82):
                    profiles.append((b3, b4, b5, b6))
    max4, max5, max6 = (max(s * row[s - 3] for row in profiles)
                         for s in (4, 5, 6))
    mask = (1 << (max4 + 1)) - 1
    states = {(0, 0): 1}
    layers = []
    for step in range(13):
        following = {}
        for (total5, total6), bits4 in states.items():
            for _, d4, d5, d6 in rows:
                new5, new6 = total5 + d5, total6 + d6
                if new5 > max5 or new6 > max6:
                    continue
                newbits4 = (bits4 << d4) & mask
                if newbits4:
                    key = (new5, new6)
                    following[key] = following.get(key, 0) | newbits4
        states = following
        layers.append({'points': step + 1, 'degree56_states': len(states)})

    # The d3 sum need not be tracked separately: summing the 13 pair identities
    # gives 858; a target satisfying T=286 then has sum(d3) = 3*b3.
    survivors = [row for row in profiles
                 if states.get((5*row[2], 6*row[3]), 0) & (1 << (4*row[1]))]
    expected81 = {(18+2*k,62-3*k,k,1) for k in range(7,14)}
    expected82 = {(14+2*k,68-3*k,k,0) for k in range(10,18)} | {(40,34,5,3),(42,31,6,3),(44,28,7,3)}
    assert {row for row in survivors if sum(row)==81} == expected81
    assert {row for row in survivors if sum(row)==82} == expected82
    result = {
        'status':'PASSED',
        'expected_profile_sets_matched':True,
        'local_domain_ledger':ledger,
        'scope': 'Aggregate integer compositions of 13 rows from allowed214; conditional on that local domain',
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'table': str(table),
        'table_sha256': sha256(table.read_bytes()).hexdigest(),
        'table_rows': len(rows),
        'candidate_domain': 'All nonnegative (b3,b4,b5,b6) with T=286, B in {81,82}, b6<=4; no other global filters',
        'profile_order': ['b3', 'b4', 'b5', 'b6'],
        'candidate_counts': {str(B): sum(sum(row) == B for row in profiles)
                             for B in (81, 82)},
        'survivors': {str(B): sorted(row for row in survivors if sum(row) == B)
                      for B in (81, 82)},
        'layers': layers,
        'seconds': time.monotonic() - started,
    }
    target = args.output or Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
