#!/usr/bin/env python3
"""Independent exact replay of a positive rooted pseudoline wiring trace.

This certifies the claimed allowable sequence and incidence multiplicities.
It makes no claim that the pseudolines are straight-line realizable.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(data, expected_t=None, expected_a=None):
    require(data['answer'] == 'YES', 'A positive trace is required')
    t, a, groups = data['t'], data['a'], data['groups']
    require(len(t) == len(a) == 5, 'Expected multiplicities 2 through 6')
    if expected_t is not None:
        require(t == list(expected_t), 'Wrong multiplicity input')
    if expected_a is not None:
        require(a == list(expected_a), 'Wrong root input')
    require(Counter(groups) == Counter({k-1: a[k-2] for k in range(2,7) if a[k-2]}),
            'Wrong parallel-group multiset')
    require(sum(groups) == 12 and min(groups) >= 1, 'Wrong number of wires')
    permutation = []
    vertices = []
    offset = 0
    for size in groups:
        members = list(range(offset, offset+size))
        permutation.extend(reversed(members))
        vertices.append(tuple(members+[12]))  # The chosen root line is label 12.
        offset += size
    require(data['initial'] == permutation, 'Initial permutation mismatch')
    initial_inversions = sum(permutation[i] > permutation[j] for i, j in combinations(range(12),2))
    remaining = [t[i]-a[i] for i in range(5)]
    require(min(remaining) >= 0 and data['residual'] == remaining, 'Residual events must be t-a')
    finite_budget = sum((k*(k-1)//2)*remaining[k-2] for k in range(2,7))
    require(initial_inversions == data['initial_inversions'], 'Initial inversion count mismatch')
    require(finite_budget == data['finite_pair_budget'] and initial_inversions+finite_budget == 66,
            'Event accounting mismatch')
    for number, (start, size) in enumerate(data['moves']):
        require(2 <= size <= 6 and 0 <= start <= 12-size, 'Invalid move location/size')
        segment = permutation[start:start+size]
        require(segment == sorted(segment), f'Move {number} does not reverse an increasing block')
        require(remaining[size-2] > 0, f'Move {number} exceeds event multiplicity')
        remaining[size-2] -= 1
        vertices.append(tuple(sorted(segment)))
        permutation[start:start+size] = reversed(segment)
    require(remaining == [0]*5, 'Some finite events were not performed')
    require(permutation == list(reversed(range(12))), 'Trace does not end in the complete reverse order')
    incidence_counts = Counter(len(vertex) for vertex in vertices)
    require([incidence_counts[k] for k in range(2,7)] == t, 'Wrong total intersection multiplicities')
    pair_counts = Counter(pair for vertex in vertices for pair in combinations(sorted(vertex),2))
    require(set(pair_counts) == set(combinations(range(13),2)) and set(pair_counts.values()) == {1},
            'Each pair of the thirteen projective pseudolines must meet exactly once')
    sigma = t[0]-t[2]-2*t[3]-3*t[4]-3
    require(sigma == 1, 'Trace is not a defect-one input')
    return {'status': 'VERIFIED_ALLOWABLE_TRACE', 'wires': 12, 'projective_pseudolines': 13,
            'pair_count': len(pair_counts), 'root_groups': groups, 'finite_events': len(data['moves']),
            'initial_inversions': initial_inversions, 'finite_pair_budget': finite_budget,
            'multiplicities': t, 'melchior_defect': sigma, 'vertices': [list(v) for v in vertices],
            'scope': 'Positive allowable-sequence witness only; straight-line realizability is not established.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.trace.read_text())), indent=2))
