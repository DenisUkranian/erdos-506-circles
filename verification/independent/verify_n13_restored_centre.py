#!/usr/bin/env python3
"""Independent arithmetic audit of the short n13 restored-centre proof.

No project data files, third-party packages, retained counts or external solver.
The geometric inequalities and the two Cuntz equality rows are mathematical
inputs explained in n13-restored-centre-proof.md, not proved by this script.
"""

from itertools import product
from math import comb
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    n = 13
    circle_bounds = {}
    for m in range(7, n):
        r = n - m
        circle = 1 + r * comb(m, 2) - comb(r + 1, 2) * (m // 2)
        line = r * comb(m, 2) - comb(r, 2) * (m // 2)
        require(line >= circle > 60, f"carrier {m}")
        circle_bounds[m] = circle

    # Five six-blocks: among 13 degrees totaling 30, balancing minimizes
    # the sum of binomial degree moments.
    quotient, remainder = divmod(30, n)
    minimum_moment = ((n - remainder) * comb(quotient, 2)
                      + remainder * comb(quotient + 1, 2))
    require(minimum_moment == 21 > 2 * comb(5, 2), "six-block cap")

    cuntz_rows = {(8, 10, 3, 1), (9, 7, 6, 0)}
    local_rows = []
    for d6 in range(66 // 10 + 1):
        for d5 in range(66 // 6 + 1):
            for d4 in range(66 // 3 + 1):
                d3 = 66 - 3 * d4 - 6 * d5 - 10 * d6
                sigma = d3 - d5 - 2 * d6 - 3
                lam = 2 * d3 + 3 * d4 + 4 * d5 + 5 * d6 - 60
                if min(d3, sigma, lam) < 0:
                    continue
                row = (d3, d4, d5, d6)
                if sigma == 0 and row not in cuntz_rows:
                    continue
                require(sigma + lam == 3 * (sum(row) - 21), "local identity")
                require(sigma + lam >= 3, "local combined slack")
                require(d6 < 2 or sigma >= 1, "local six-degree slack")
                local_rows.append(row)
    require(len(local_rows) == 256, "local arithmetic universe")

    # B<=86: at most six rich lines per point, hence L<=13*6/3=26;
    # q<=60 gives B<=86. Every raw profile is covered by these ranges.
    raw_count = 0
    surviving = []
    for h in range(5):
        for k in range(286 // 10 + 1):
            for b4 in range(286 // 4 + 1):
                b3 = 286 - 4 * b4 - 10 * k - 20 * h
                B = b3 + b4 + k + h
                if b3 < 0 or B > 86:
                    continue
                raw_count += 1
                K = 3 * b3 - 5 * k - 12 * h - 39
                A = 6 * b3 + 12 * b4 + 20 * k + 30 * h - 780
                U = 156 + K - 9 * (B - 60)
                require(K == 4 * B - 325 + k + 4 * h, "K identity")
                require(K + A == 8 * B - 533 - 3 * k - 10 * h,
                        "combined global identity")
                require(U == 371 - 5 * B + k + 4 * h, "U identity")
                require((B + h) % 3 == 1, "triple congruence")
                if K < 0 or A < 0 or K + A < 39 or U < 0:
                    continue
                surviving.append((B, b3, b4, k, h, K, A, U))
    expected = [(78, 36, 35, 3, 4, 6, 36, 0),
                (78, 38, 32, 4, 4, 7, 32, 1)]
    require(surviving == expected, f"profiles: {surviving}")

    degrees = []
    for a0, a1, a2, a3 in product(range(14), repeat=4):
        a4 = 13 - a0 - a1 - a2 - a3
        if a4 < 0:
            continue
        a = (a0, a1, a2, a3, a4)
        if sum(j * a[j] for j in range(5)) != 24:
            continue
        I = sum(comb(j, 2) * a[j] for j in range(5))
        require(I == 11 + a0 + a3 + 3 * a4, "degree moment identity")
        if I <= 12:
            require(sum(a[2:]) >= 10, "at least ten positive-slack points")
            degrees.append(a)
    require(sorted(degrees) == sorted([(0, 2, 11, 0, 0),
                                      (1, 0, 12, 0, 0),
                                      (0, 3, 9, 1, 0)]), "degree census")
    require(all(row[5] < 10 for row in surviving), "final contradiction")
    require(1 + comb(12, 2) - 6 == 61, "attainment count")
    print(json.dumps({"status": "PASS", "circle_carrier_bounds": circle_bounds,
                      "local_rows_from_basic_inequalities_and_Cuntz": len(local_rows),
                      "raw_global_profiles": raw_count,
                      "aggregate_survivors": surviving,
                      "four_six_block_degree_patterns": degrees,
                      "independent_of_archived_n13_tables": True}, indent=2))


if __name__ == "__main__":
    main()
