#!/usr/bin/env python3
"""Read-only arithmetic audit of the released n=14 root-search model.

This does not run or certify a pseudoline enumeration.  It checks the exact
inversion-count obstruction created by the released root_local12.cpp model,
and records the number of cyclic root-size orders omitted by sorted starts.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import json
import argparse

if not __debug__:
    raise SystemExit("Run without Python -O: audit assertions are required.")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--n14-dir", required=True, type=Path, help="Extracted predecessor n=14/01_COMPLETE_WORKING_PACKAGE directory")
parser.add_argument("--output", type=Path, default=Path("root_model_audit.json"))
args = parser.parse_args()
N14 = args.n14_dir


def cycle_reps(groups):
    counts = Counter(groups)
    length = len(groups)
    answer = set()
    current = []

    def rec():
        if len(current) == length:
            s = tuple(current)
            answer.add(min(q[i:] + q[:i]
                           for q in (s, s[::-1])
                           for i in range(length)))
            return
        for g in sorted(counts):
            if counts[g]:
                counts[g] -= 1
                current.append(g)
                rec()
                current.pop()
                counts[g] += 1
    rec()
    return answer


def budget(c):
    return sum(comb(k, 2) * c[k - 2] for k in range(2, 7))


jobs = []
for index, line in enumerate((N14 / "sigma1/sigma1_jobs.txt").read_text().splitlines()):
    ti, ts, aa = line.split("|")
    t, a = tuple(map(int, ts.split())), tuple(map(int, aa.split()))
    groups = tuple(g for g in range(5, 0, -1) for _ in range(a[g - 1]))
    initial = sum(comb(g, 2) for g in groups)
    correct = tuple(x - y for x, y in zip(t, a))
    old = tuple(correct[i] + (a[i + 1] if i < 4 else 0) for i in range(5))
    assert sum(groups) == 12
    assert budget(t) == comb(13, 2)
    assert initial + budget(correct) == comb(12, 2)
    assert budget(old) == comb(12, 2)
    assert initial > 0
    jobs.append(dict(index=index, type_index=int(ti), t=t, a=a, groups=groups,
                     initial_inversions=initial, old_counts=old,
                     old_remaining_pair_budget=budget(old),
                     correct_counts=correct,
                     correct_remaining_pair_budget=budget(correct),
                     cyclic_root_size_orders=len(cycle_reps(groups))))
assert len(jobs) == 86

# A separate, explicit real arrangement illustrating the same model error.
# Twelve points on y=x^2, plus the midpoint of the first two points.
# Its projective dual is a 13-line arrangement with exactly one triple point.
points = [(Fraction(i), Fraction(i*i)) for i in range(1, 13)]
points.append((Fraction(3, 2), Fraction(5, 2)))
lines = {}
for i, j in combinations(range(13), 2):
    x, y = points[i]
    u, v = points[j]
    c = (y-v, u-x, x*v-u*y)
    scale = next(z for z in c if z)
    normalized = tuple(z/scale for z in c)
    lines[normalized] = tuple(k for k, (a, b) in enumerate(points)
                              if normalized[0]*a + normalized[1]*b + normalized[2] == 0)
profile = Counter(map(len, lines.values()))
assert profile == {2: 75, 3: 1}
root_types = Counter(len(v) for v in lines.values() if 0 in v)
assert root_types == {2: 10, 3: 1}

generic_roots = []
for a in [(4, 3, 1), (2, 4, 1), (0, 5, 1), (1, 3, 2), (1, 6, 0)]:
    groups = tuple(g for g in (3, 2, 1) for _ in range(a[g-1]))
    assert sum(groups) == 13
    generic_roots.append(dict(a2_a3_a4=a, sorted_groups=groups,
                              cyclic_root_size_orders=len(cycle_reps(groups))))

result = dict(
    status="CONFIRMED_RELEASED_MODEL_DOUBLE_COUNTS_ROOT_EVENTS",
    jobs=len(jobs),
    initial_inversions_min=min(j["initial_inversions"] for j in jobs),
    initial_inversions_max=max(j["initial_inversions"] for j in jobs),
    total_cyclic_root_size_cases=sum(j["cyclic_root_size_orders"] for j in jobs),
    all_old_remaining_pair_budgets=66,
    generic_root_size_coverage=generic_roots,
    real_counterexample_to_general_model=dict(
        points=[[str(x), str(y)] for x, y in points],
        dual_t2_t3_t4_t5_t6=[75, 1, 0, 0, 0],
        root_a2_a3_a4_a5_a6=[10, 1, 0, 0, 0],
        initial_inversions=1,
        correct_remaining_double_events=65,
        released_remaining_double_events=66,
        scope="Illustrates unsoundness of the general search model; not a sigma=1 arrangement and not a counterexample to f(14)=73."),
    records=jobs,
)
out = args.output
out.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: v for k, v in result.items() if k not in {"records", "real_counterexample_to_general_model"}}, indent=2))
