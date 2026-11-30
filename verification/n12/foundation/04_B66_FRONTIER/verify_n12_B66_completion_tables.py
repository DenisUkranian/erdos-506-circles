#!/usr/bin/env python3
"""Independent audit of the archived B=66 completion tables.

The tables are produced by the C++ enumerator.  This verifier independently
checks every block profile, every triple exactly once, every local row, and the
exact maximum possible number of line blocks.  It uses only Python's standard
library and does not trust the C++ line-clique result.
"""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path


HERE = Path(__file__).resolve().parent
CARRIER = (1 << 6) - 1
FORBIDDEN = {
    (8, 9, 0, 2),
    (9, 6, 3, 1),
    (10, 3, 6, 0),
    (11, 4, 2, 2),
    (4, 17, 0, 0),
}


def points(mask):
    return tuple(point for point in range(12) if mask >> point & 1)


def valid_local_row(row):
    d3, d4, d5, d6 = row
    assert d3 + 3 * d4 + 6 * d5 + 10 * d6 == 55
    defect = d3 - d5 - 2 * d6 - 3
    assert defect >= 0
    assert 2 * d3 + 3 * d4 + 4 * d5 + 5 * d6 >= 52
    if defect == 0:
        assert row == (7, 8, 4, 0)
    assert row not in FORBIDDEN


def color_bound(vertices, adjacent):
    classes = []
    for vertex in vertices:
        for color, independent in enumerate(classes):
            if all(other not in adjacent[vertex] for other in independent):
                independent.append(vertex)
                break
        else:
            classes.append([vertex])
    order = []
    bounds = []
    for color, independent in enumerate(classes, 1):
        order.extend(independent)
        bounds.extend([color] * len(independent))
    return order, bounds


def has_clique(blocks, target):
    adjacent = [set() for _ in blocks]
    for left, right in combinations(range(len(blocks)), 2):
        if (blocks[left] & blocks[right]).bit_count() <= 1:
            adjacent[left].add(right)
            adjacent[right].add(left)

    def recurse(candidates, chosen):
        need = target - chosen
        if need == 0:
            return True
        if len(candidates) < need:
            return False
        order, bounds = color_bound(candidates, adjacent)
        active = set(candidates)
        for index in range(len(order) - 1, -1, -1):
            if chosen + bounds[index] < target:
                return False
            vertex = order[index]
            if vertex not in active:
                continue
            next_candidates = sorted(
                other for other in active
                if other != vertex and other in adjacent[vertex]
            )
            if recurse(next_candidates, chosen + 1):
                return True
            active.remove(vertex)
        return False

    return recurse(list(range(len(blocks))), 0)


def audit_completion(blocks, b5, claimed_maximum):
    assert len(blocks) == len(set(blocks)) == 66
    assert Counter(mask.bit_count() for mask in blocks) == Counter({
        3: 20 + 2 * b5,
        4: 45 - 3 * b5,
        5: b5,
        6: 1,
    })
    assert [mask for mask in blocks if mask.bit_count() == 6] == [CARRIER]

    coverage = Counter()
    for block in blocks:
        support = points(block)
        for triple in combinations(support, 3):
            coverage[triple] += 1
    assert len(coverage) == 220
    assert set(coverage.values()) == {1}

    local = [[0, 0, 0, 0] for _ in range(12)]
    for block in blocks:
        size = block.bit_count()
        for point in points(block):
            local[point][size - 3] += 1
    for row in local:
        valid_local_row(tuple(row))

    assert has_clique(blocks, claimed_maximum)
    assert not has_clique(blocks, claimed_maximum + 1)


def audit_table(b5, expected_by_system, expected_maxima):
    path = HERE / f"B66_b5_{b5}_completions.txt"
    rows = path.read_text(encoding="utf-8").splitlines()
    counts = defaultdict(int)
    maxima = Counter()
    for line_number, line in enumerate(rows, 1):
        data = list(map(int, line.split()))
        assert len(data) == 69, (path.name, line_number, len(data))
        system, local_id, claimed_maximum, *blocks = data
        assert local_id == counts[system]
        counts[system] += 1
        maxima[claimed_maximum] += 1
        audit_completion(blocks, b5, claimed_maximum)
    assert [counts[index] for index in range(len(expected_by_system))] == \
        expected_by_system
    assert maxima == Counter(expected_maxima)
    global_maximum = max(maxima)
    print(f"b5={b5}: systems={len(expected_by_system)} "
          f"completions={len(rows)} exact_line_maximum={global_maximum} "
          f"distribution={dict(sorted(maxima.items()))}")


def main():
    audit_table(6, [2, 2, 2, 2, 2, 31, 2, 31], {14: 20, 15: 54})
    audit_table(8, [45], {14: 45})
    print("B=66 COMPLETION TABLES: INDEPENDENT AUDIT PASSED")


if __name__ == "__main__":
    main()
