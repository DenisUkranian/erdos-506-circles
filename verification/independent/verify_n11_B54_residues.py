#!/usr/bin/env python3
"""Arithmetic audit of the independent B54 n11 k=4,5,6 terminals."""

from fractions import Fraction
from itertools import product
from math import ceil, comb
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    require(4 <= Fraction(20, 3), "Langer collinearity cap")
    require(ceil(Fraction(130, 3)) == 44, "Langer integer incidence threshold")
    require((90 - 44) // 8 == 5, "local five-degree cap")
    f = [(1 - j) % 3 for j in range(6)]
    require(f == [1, 0, 2, 1, 0, 2], "residues")
    for j in range(6):
        require(f[j] >= 5 * j - 5 - 3 * comb(j, 2), "first residue bound")
        require(f[j] >= 2 * j - 2 - comb(j, 2), "second residue bound")
        residual = 3 * (j == 0) + (j == 2) + 4 * (j == 5)
        require(f[j] == 2 * j - 2 - comb(j, 2) + residual,
                "exact second residue identity")
        require((1 - j - 1) % 3 >= f[j] - 1, "four-line residue change")

    results = {}
    expected_minimum = {4: 9, 5: 10, 6: 8}
    for k in (4, 5, 6):
        b3, b4 = 17 + 2 * k, 37 - 3 * k
        require(b3 + b4 + k == 54, "block count")
        require(b3 + 4 * b4 + 10 * k == comb(11, 3), "triple count")
        K = 3 * b3 - 5 * k - 33
        require(K == 18 + k, "global Melchior slack")
        require(110 + K - 9 * (54 - 40) == k + 2, "restored budget")
        budgets = [(e, l4, l5, k + 2 - 9 * e - 7 * l4 - 16 * l5)
                   for e, l4, l5 in product(range(k + 3), repeat=3)
                   if 9 * e + 7 * l4 + 16 * l5 <= k + 2]
        require(all(e == 0 and l5 == 0 and l4 <= 1 for e, l4, l5, q in budgets),
                "only zero or one four-line")

        histograms = []
        equality = []
        for a0, a1, a2, a3, a4 in product(range(12), repeat=5):
            a5 = 11 - a0 - a1 - a2 - a3 - a4
            if a5 < 0:
                continue
            a = (a0, a1, a2, a3, a4, a5)
            if sum(j * a[j] for j in range(6)) != 5 * k:
                continue
            if any(a[j] for j in range(k + 1, 6)):
                continue
            I = sum(comb(j, 2) * a[j] for j in range(6))
            if I > k * (k - 1):
                continue
            R = sum(f[j] * a[j] for j in range(6))
            require(R >= 25 * k - 55 - 3 * I, "summed first inequality")
            require(R == 10 * k - 22 - I + 3 * a0 + a2 + 4 * a5,
                    "summed second identity")
            require(R >= expected_minimum[k], "required residue lower bound")
            histograms.append((a, I, R))
            if k == 6 and R == 8:
                equality.append(a)
        require(min(row[2] for row in histograms) == expected_minimum[k],
                "sharp independently enumerated lower bound")
        for e, l4, l5, Q in budgets:
            lower = expected_minimum[k] - 4 * l4
            if k == 6 and l4 == 0:
                require(Q == lower == 8, "unique equality branch")
            else:
                require(lower > Q, "strict residue contradiction")
        if k == 6:
            require(equality == [(0, 2, 0, 8, 1, 0)], "equality degree histogram")
            require(8 * comb(3, 2) + comb(4, 2) == 2 * comb(6, 2),
                    "all pair intersections tight")
            require((4 - 1) % 2 == 1
                    and all((j - 1) % 2 == 0 for j in (1, 3))
                    and (5 * 2) % 2 == 0, "final parity contradiction")
        results[k] = {"profile": [b3, b4, k, 0], "line_budgets": budgets,
                      "degree_histogram_count": len(histograms),
                      "minimum_R": expected_minimum[k],
                      "equality_histograms": equality}

    print(json.dumps({"status": "PASS", "profiles": results,
                      "uses_archived_orbit_data": False,
                      "uses_Cuntz_classification": False}, indent=2))


if __name__ == "__main__":
    main()
