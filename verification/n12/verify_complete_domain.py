#!/usr/bin/env python3
"""Complete n=12 arithmetic reduction from the carrier bound, independently.

External mathematical inputs: real Melchior, the stated real Langer incidence
bound, and the precise eleven-line Melchior-equality classification documented
in COMPLETE_DOMAIN_PROOF.md. The four elementary geometric local exclusions
are supplied with their proof and independently replayed finite checks. The
23 further exclusions must have passed the fresh rooted local classifier.

This program uses all remaining 129 local rows, not the scoped 97-row table,
and does not use any inherited global B>=63, B>=67, or 25-profile reduction.
"""
import argparse
import importlib.util
import json
from pathlib import Path

GEOMETRIC_FORBIDDEN = {(8,9,0,2), (9,6,3,1), (10,3,6,0), (11,4,2,2)}


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, f'cannot load {path}')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def local_universe(root):
    path = root/'local/n12_impossible22.tsv'
    excluded_list = [tuple(map(int, line.split())) for line in path.read_text().splitlines() if line.strip()]
    require(len(excluded_list) == len(set(excluded_list)) == 23,
            'fresh local classification must supply exactly 23 distinct NO rows')
    excluded = set(excluded_list)
    require((12,1,5,1) in excluded, 'missing newly classified NO row')
    require((7,8,4,0) not in excluded, 'realizable simplicial row excluded')
    arithmetic = []
    for d6 in range(6):
        for d5 in range(10):
            for d4 in range(19):
                d3 = 55-3*d4-6*d5-10*d6
                row = (d3,d4,d5,d6)
                sigma = d3-d5-2*d6-3
                if d3 < 0 or sigma < 0:
                    continue
                if 2*d3+3*d4+4*d5+5*d6 < 52:
                    continue
                # Explicit external equality-classification input, not an
                # arithmetic consequence of Melchior alone.
                if sigma == 0 and row != (7,8,4,0):
                    continue
                arithmetic.append(row)
    require(len(arithmetic) == 155, 'unexpected basic local universe')
    rows = [row for row in arithmetic if row not in excluded | GEOMETRIC_FORBIDDEN]
    require(len(rows) == 129 and (7,8,4,0) in rows, 'unexpected retained universe')
    local_proof = load_module(
        root/'foundation/01_B63_FOUNDATION/verify_n12_B63_terminal_B64_frontier.py',
        '_n12_geometric_local_lemmas')
    require(local_proof.FORBIDDEN == GEOMETRIC_FORBIDDEN, 'geometric lemma set mismatch')
    local_proof.audit_8902_counting()
    packets = local_proof.canonical_9631_triple_packets()
    require(len(packets) == 4, 'four-orbit local lemma not reproduced')
    local_proof.audit_10360_counting()
    local_proof.audit_11422_counting()
    return arithmetic, rows


def raw_profiles():
    result = []
    # b6<=4 follows from the pair moment of any five putative six-blocks.
    # b5<=22 and b4<=55 follow from the exact triple partition.
    for b6 in range(5):
        for b5 in range(23):
            for b4 in range(56):
                b3 = 220-4*b4-10*b5-20*b6
                B = b3+b4+b5+b6
                if b3 >= 0 and B <= 70:
                    result.append((B,b3,b4,b5,b6))
    require(len(result) == 920, 'unexpected complete raw profile list')
    return sorted(result)


def aggregate_profiles(rows, raw):
    max4 = max(4*p[2] for p in raw)
    max5 = min(12*max(r[2] for r in rows), max(5*p[3] for p in raw))
    max6 = max(6*p[4] for p in raw)
    mask = (1 << (max4+1))-1
    # Bit d4 records exactly an attainable aggregate d4 degree. Other keys
    # are the exact aggregate d5,d6 degrees after the indicated point count.
    states = {(0,0): 1}
    for _ in range(12):
        following = {}
        for (sum5,sum6), bits in states.items():
            for _,d4,d5,d6 in rows:
                a,b = sum5+d5,sum6+d6
                if a > max5 or b > max6:
                    continue
                value = (bits << d4) & mask
                if value:
                    following[(a,b)] = following.get((a,b),0) | value
        states = following
    output = []
    for B,b3,b4,b5,b6 in raw:
        if not states.get((5*b5,6*b6),0) & (1 << (4*b4)):
            continue
        K = 3*b3-5*b5-12*b6-36
        U = 132+K-9*(B-50)
        output.append(dict(B=B, profile=[b3,b4,b5,b6], sigma_sum=K,
                           kappa_bound=U))
    require(len(output) == 42, 'unexpected aggregate profile count')
    return output


def tagged_composition(rows, profile, e, l4, l5):
    B = profile['B']
    b3,b4,b5,b6 = profile['profile']
    K = profile['sigma_sum']
    Q = profile['kappa_bound']-9*e-7*l4-16*l5
    require(Q >= 0, 'negative budget passed to tagged DP')
    target5,target6 = 5*b5,6*b6
    choices = set()
    for d3,d4,d5,d6 in rows:
        if d3 > b3 or d4 > b4 or d5 > b5 or d6 > b6:
            continue
        sigma = d3-d5-2*d6-3
        if sigma > K:
            continue
        for a in range(min(d4,l4)+1):
            for b in range(min(d5,l5)+1):
                for kappa in range(Q+1):
                    numerator = 11+sigma-4*a-5*b-kappa
                    if numerator < 0 or numerator % 3:
                        continue
                    l3_at = numerator//3
                    if l3_at > d3 or 2*l3_at+3*a+4*b > 11:
                        continue
                    choices.add((d5,d6,kappa,a,b,sigma))
    sigma_mask = (1 << (K+1))-1
    # Keys: sum d5, sum d6, sum kappa, sum ell4(p), sum ell5(p).
    # Bits: exact sum sigma. The remaining global degree and line-incidence
    # equalities follow from the local pair, sigma, and restored identities.
    states = {(0,0,0,0,0):1}
    for _ in range(12):
        following = {}
        for (x5,x6,xk,x4,xl5), bits in states.items():
            for d5,d6,kappa,a,b,sigma in choices:
                key = (x5+d5,x6+d6,xk+kappa,x4+a,xl5+b)
                if key[0] > target5 or key[1] > target6 or key[2] > Q:
                    continue
                if key[3] > 4*l4 or key[4] > 5*l5:
                    continue
                value = (bits << sigma) & sigma_mask
                if value:
                    following[key] = following.get(key,0) | value
        states = following
    present = bool(states.get((target5,target6,Q,4*l4,5*l5),0) & (1 << K))
    return present, len(choices)


def main():
    require(__debug__, 'Imported geometric proof checks require Python assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    # Exact arithmetic check of the finite carrier bounds used before this DP.
    carrier_bounds = {}
    for m in range(7,12):
        k = 12-m
        bound = 1+k*(m*(m-1)//2-m//2)-(k*(k-1)//2)*(m//2)
        require(bound >= 51, f'carrier m={m} not excluded')
        carrier_bounds[m] = bound
    require(6*(2*1//2)+6*(3*2//2) == 24 > 2*(5*4//2),
            'five-six-block convexity certificate failed')
    arithmetic, rows = local_universe(args.root)
    raw = raw_profiles()
    aggregate = aggregate_profiles(rows,raw)
    eligible = [p for p in aggregate if p['kappa_bound'] >= 0]
    require(len(eligible) == 13, 'unexpected nonnegative-kappa profile count')
    tagged = []
    for profile in eligible:
        U = profile['kappa_bound']
        require(U < 27, 'a six-point line branch needs explicit handling')
        options = []
        for e in range(U//9+1):
            for l4 in range(min(profile['profile'][1],U//7)+1):
                for l5 in range(min(profile['profile'][2],U//16)+1):
                    if 9*e+7*l4+16*l5 > U:
                        continue
                    present, choice_count = tagged_composition(rows,profile,e,l4,l5)
                    if present:
                        options.append(dict(e=e,l4=l4,l5=l5,
                                            local_tagged_choices=choice_count))
        tagged.append(dict(**profile, tagged_survivors=options))
    remaining = [p for p in tagged if p['tagged_survivors']]
    require([(p['B'],p['profile']) for p in remaining] == [
        (65,[24,39,0,2]), (66,[32,27,6,1])], 'unclosed profile outside two explicit terminals')
    require([[t['e'],t['l4'],t['l5']] for t in remaining[0]['tagged_survivors']]
            == [[0,0,0],[1,0,0]], 'unexpected B65 line types')
    require([[t['e'],t['l4'],t['l5']] for t in remaining[1]['tagged_survivors']]
            == [[0,0,0]], 'unexpected B66 line types')
    output = dict(status='N12_COMPLETE_DOMAIN_PASSED',
                  scope='Complete arithmetic reduction from the stated carrier/incidence/classification inputs; the two remaining geometric/completion terminals must be run separately.',
                  external_inputs=['real Melchior inequality',
                                   'Langer incidence lower bound 52 for the inverted eleven points',
                                   'eleven-line Melchior-equality classification with multiplicities at most five'],
                  local_inputs=['23 freshly classified rooted NO types',
                                'four elementary real-projective geometric local exclusions'],
                  carrier_bounds=carrier_bounds,
                  basic_local_rows=len(arithmetic), retained_local_rows=len(rows),
                  raw_profiles=len(raw), aggregate_profiles=aggregate,
                  tagged_profiles=tagged, remaining_profiles=remaining)
    encoded=json.dumps(output,indent=2)+'\n'
    if args.json:
        args.json.write_text(encoded)
    print(encoded)


if __name__ == '__main__':
    main()
