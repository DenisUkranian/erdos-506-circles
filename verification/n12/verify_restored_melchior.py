#!/usr/bin/env python3
"""Exact arithmetic terminal for the corrected inherited n=12 frontier.

The geometric restored-centre lemma is proved in RESTORED_MELCHIOR.md. This
program checks its integer consequences, not the geometry by assertion.
Completeness of the 39 degree tables is checked separately by
verify_degree_regeneration.py. No retained search transcript is consumed.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json


R = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows(path):
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.startswith('#')]


def high_blocks(b6, rep):
    if b6 == 0:
        return []
    first = list(range(6))
    if b6 == 1:
        return [first]
    require(b6 == 2 and 0 <= rep <= 2, 'Unsupported six-block pattern')
    return [first, list(range(rep)) + list(range(6, 12 - rep))]


def verify():
    allowed_path = R / 'local/n12_allowed96.tsv'  # Legacy name; 97 rows.
    allowed = read_rows(allowed_path)
    require(len(allowed) == len(set(allowed)) == 97, 'Expected 97 distinct local rows')
    require((7, 8, 4, 0) in allowed, 'The simplicial local type must be retained')
    for row in allowed:
        require(len(row) == 4 and min(row) >= 0, 'Malformed local row')
        d3, d4, d5, d6 = row
        require(d3 + 3*d4 + 6*d5 + 10*d6 == 55, 'Local pair identity failed')
        require(d3 - d5 - 2*d6 >= 3, 'Local Melchior inequality failed')
        require(2*d3 + 3*d4 + 4*d5 + 5*d6 >= 52, 'Inherited local incidence bound failed')
        require(3*sum(row)-57 >= 0, 'Local defect must be nonnegative')
        if d6 == 0:
            # Pair identity implies d3 == 1 (mod 3); radial lines have size 3.
            require(d3 % 3 == 1, 'Local modular pair identity failed')
            require((11 + d3 - d5 - 3) % 3 == (-d5) % 3,
                    'Restored-centre residue identity failed')
    expected = ([(67, 16+2*k, 51-3*k, k, 0) for k in range(6, 13)]
                + [(68, 28+2*k, 38-3*k, k, 2) for k in range(7)]
                + [(69, 24+2*k, 44-3*k, k, 1) for k in range(1, 12)])
    profiles = read_rows(R / 'degree/profiles25.tsv')
    require(profiles == expected, 'Inherited profile list differs from the stated frontier')
    table_dir = R / 'degree/degree_tables'
    results = []
    summaries = []
    hashes = {'local/n12_allowed96.tsv': hashlib.sha256(allowed_path.read_bytes()).hexdigest()}
    for B, b3, b4, b5, b6 in profiles:
        profile = [b3, b4, b5, b6]
        require(sum(profile) == B, 'Generalized-block count identity failed')
        require(b3 + 4*b4 + 10*b5 + 20*b6 == 220, 'Global triple identity failed')
        K = 3*b3 - 5*b5 - 12*b6 - 36
        minimum_lines = B - 50
        U = 132 + K - 9*minimum_lines
        counts = []
        for rep in (range(3) if b6 == 2 else range(1)):
            stem = f'B{B}_b3{b3}_b4{b4}_k{b5}_h{b6}_r{rep}'
            path = table_dir / (stem + '.tsv')
            lines = path.read_text().splitlines()
            header = ['n', 'b3', 'b4', 'b5', 'b6', 'rep'] + [f'd{i}' for i in range(12)]
            require(bool(lines) and lines[0].split() == header, 'Invalid table header: ' + stem)
            vectors = []
            H = high_blocks(b6, rep)
            local_six = [sum(p in block for block in H) for p in range(12)]
            for line in lines[1:]:
                require(bool(line.strip()), 'Blank degree row: ' + stem)
                full = tuple(map(int, line.split()))
                require(len(full) == 18 and full[:6] == (12, b3, b4, b5, b6, rep),
                        'Invalid degree metadata: ' + stem)
                vector = full[6:]
                require(min(vector) >= 0 and max(vector) <= b5 and sum(vector) == 5*b5,
                        'Invalid five-block degree sum: ' + stem)
                for p, degree5 in enumerate(vector):
                    require(any(row[2:] == (degree5, local_six[p]) for row in allowed),
                            'Degree has no supporting local row: ' + stem)
                vectors.append(vector)
            require(len(vectors) == len(set(vectors)), 'Duplicate degree vectors: ' + stem)
            meta = json.loads((table_dir / (stem + '.json')).read_text())
            require(meta['profile'] == profile and meta['n'] == 12 and meta['H'] == H
                    and meta['vectors'] == len(vectors), 'Degree JSON mismatch: ' + stem)
            counts.append(len(vectors))
            hist = Counter(sum((-degree) % 3 for degree in vector) for vector in vectors)
            if U < 0:
                reason = 'negative_restored_melchior_budget'
            elif B == 67 and b6 == 0 and 9 <= b5 <= 12:
                # A line of size >=4 costs at least 4^2-3^2=7 beyond 9L.
                require(U < 7, 'Cannot force all rich lines to have size three')
                require(all(residue > U for residue in hist), 'OPEN residue vector: ' + stem)
                reason = 'positive_residue_exceeds_restored_melchior_budget'
            else:
                require((B, b5, b6, U) == (68, 6, 2, 0), 'Uncovered aggregate profile')
                require(not vectors, 'OPEN B68 k6 degree vector')
                reason = 'regenerated_degree_domain_empty'
            hashes[str(path.relative_to(R))] = hashlib.sha256(path.read_bytes()).hexdigest()
            results.append({'B': B, 'profile': profile, 'rep': rep, 'vectors': len(vectors),
                            'sigma_sum': K, 'minimum_rich_lines': minimum_lines,
                            'kappa_budget': U, 'residue_histogram': dict(sorted(hist.items())),
                            'reason': reason})
        summaries.append({'B': B, 'profile': profile, 'vectors_by_rep': counts, 'total': sum(counts)})
    require(summaries == json.loads((R / 'degree/PROFILE_SUMMARY_REBUILT.json').read_text()),
            'Corrected profile summary mismatch')
    require(len(results) == 39 and sum(x['vectors'] for x in results) == 37850,
            'The terminal must account for all 39 tables and 37850 vectors')
    expected_minima = {9: (218, 15), 10: (230, 13), 11: (71, 14), 12: (7, 12)}
    for result in results:
        k = result['profile'][2]
        if result['B'] == 67 and k in expected_minima:
            require((result['vectors'], min(result['residue_histogram'])) == expected_minima[k],
                    'Unexpected remaining B67 census/minimum')
    return {'status': 'PASS', 'profiles': 25, 'tables': 39, 'vectors': 37850,
            'nonempty_profiles': 18, 'fixed_order_terminals_used': False,
            'scope': 'Exact terminal arithmetic for the inherited 25-profile frontier; geometric lemma, earlier reductions, local coverage, and degree regeneration are explicit proof dependencies.',
            'input_sha256': hashes, 'results': results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    result = verify()
    if args.json:
        args.json.write_text(json.dumps(result, indent=2) + '\n')
    print('N12_RESTORED_MELCHIOR=PASSED profiles=25 tables=39 degree_vectors=37850 fixed_order_terminals=0')


if __name__ == '__main__':
    main()
