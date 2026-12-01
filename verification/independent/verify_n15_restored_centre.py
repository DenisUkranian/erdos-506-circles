#!/usr/bin/env python3
"""Exact standard-library arithmetic audit of the short n15 proof."""

from fractions import Fraction
from math import ceil, comb
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    carrier_bounds = {}
    for m in range(8, 15):
        r = 15 - m
        circle = 1 + r * comb(m, 2) - comb(r + 1, 2) * (m // 2)
        line = r * comb(m, 2) - comb(r, 2) * (m // 2)
        require(line >= circle >= 85, f"carrier size {m}")
        carrier_bounds[m] = {"circle": circle, "line": line}

    require(Fraction(6) <= Fraction(2 * 14, 3), "Langer collinearity cap")
    langer_bound = Fraction(14 * 17, 3)
    require(langer_bound == Fraction(238, 3), "Langer rational bound")
    require(ceil(langer_bound) == 80, "local integer incidence bound")

    # Coefficient order is constant, b3, b4, b5, b6, b7.
    T = (0, 1, 4, 10, 20, 35)
    K = (-45, 3, 0, -5, -12, -21)
    A = (-1200, 6, 12, 20, 30, 42)
    B = (0, 1, 1, 1, 1, 1)
    U = tuple(K[i] - 9 * B[i] + (210 + 9 * 84 if i == 0 else 0)
              for i in range(6))
    require(U == (921, -6, -9, -14, -21, -30), "restored-centre U")
    extra = (0, 23, 2, 0, 10, 25)
    identity = tuple(10 * K[i] + 20 * A[i] + 30 * U[i]
                     + extra[i] + 7 * T[i] for i in range(6))
    require(identity == (3180, 0, 0, 0, 0, 0), "exact dual identity")
    require(3180 - 7 * comb(15, 3) == -5, "strict contradiction")
    require(all(x >= 0 for x in extra), "nonnegative residual coefficients")
    require(1 + comb(14, 2) - 7 == 85, "attaining construction")

    print(json.dumps({"status": "PASS", "carrier_bounds": carrier_bounds,
                      "local_Langer_incidence_minimum": 80,
                      "dual_multipliers_K_A_U": [10, 20, 30],
                      "strict_gap": -5,
                      "finite_classification_inputs": [],
                      "archived_search_inputs": []}, indent=2))


if __name__ == "__main__":
    main()
