#!/usr/bin/env python3
"""Exact standard-library arithmetic audit of the independent n14 proof."""

from fractions import Fraction
from math import ceil, comb
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    carrier_bounds = {}
    for m in range(8, 14):
        r = 14 - m
        circle = 1 + r * comb(m, 2) - comb(r + 1, 2) * (m // 2)
        line = r * comb(m, 2) - comb(r, 2) * (m // 2)
        require(line >= circle >= 73, f"carrier size {m}")
        carrier_bounds[m] = {"circle": circle, "line": line}

    require(Fraction(6) <= Fraction(2 * 13, 3), "Langer collinearity cap")
    langer_bound = Fraction(13 * 16, 3)
    require(langer_bound == Fraction(208, 3), "Langer rational bound")
    require(ceil(langer_bound) == 70, "local integer incidence minimum")

    # Coefficient order is constant, b3, b4, b5, b6, b7.
    T = (0, 1, 4, 10, 20, 35)
    K = (-42, 3, 0, -5, -12, -21)
    A = (-980, 6, 12, 20, 30, 42)
    B = (0, 1, 1, 1, 1, 1)
    U = tuple(K[i] - 9 * B[i] + (182 + 9 * 72 if i == 0 else 0)
              for i in range(6))
    require(U == (788, -6, -9, -14, -21, -30), "restored-centre U")
    extra = (0, 0, 0, 12, 18, 0)
    identity = tuple(20 * K[i] + 15 * A[i] + 28 * U[i]
                     + extra[i] + 18 * T[i] for i in range(6))
    require(identity == (6524, 0, 0, 0, 0, 0), "exact dual identity")
    require(6524 - 18 * comb(14, 3) == -28, "strict contradiction")
    require(all(x >= 0 for x in extra), "nonnegative residual coefficients")
    require(1 + comb(13, 2) - 6 == 73, "attaining construction")

    print(json.dumps({"status": "PASS", "carrier_bounds": carrier_bounds,
                      "local_Langer_incidence_minimum": 70,
                      "dual_multipliers_K_A_U": [20, 15, 28],
                      "strict_gap": -28,
                      "finite_classification_inputs": [],
                      "archived_search_inputs": []}, indent=2))


if __name__ == "__main__":
    main()
