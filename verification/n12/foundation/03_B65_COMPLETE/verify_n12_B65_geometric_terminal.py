#!/usr/bin/env python3
"""Dependency-free exact geometric terminal for n=12, B=65.

Input from the companion C++ census: the sole incidence survivor has two
disjoint six-blocks, no five-blocks, and 39 four-blocks.  This verifier checks
the remaining projective classification, all 36 gluings, every possible
15-line layer, and the final real-projective obstruction.

Only Python's standard library and exact rational arithmetic are used.
"""

from fractions import Fraction
from itertools import combinations, permutations, product


N = 12
VERTICES = tuple(range(6))
EDGES = tuple(combinations(VERTICES, 2))


# ---------------------------------------------------------------------------
# Small exact multivariate-polynomial engine (lexicographic Buchberger).
# A polynomial is {exponent_tuple: Fraction}.


def clean(poly):
    return {monomial: Fraction(coefficient)
            for monomial, coefficient in poly.items() if coefficient}


def add(left, right, scale=Fraction(1)):
    result = dict(left)
    for monomial, coefficient in right.items():
        result[monomial] = result.get(monomial, Fraction(0)) + scale * coefficient
    return clean(result)


def multiply(left, right):
    result = {}
    for lm, lc in left.items():
        for rm, rc in right.items():
            monomial = tuple(a + b for a, b in zip(lm, rm))
            result[monomial] = result.get(monomial, Fraction(0)) + lc * rc
    return clean(result)


def monomial_poly(monomial, coefficient=1):
    return {tuple(monomial): Fraction(coefficient)} if coefficient else {}


def leading(poly):
    monomial = max(poly)
    return monomial, poly[monomial]


def divides(left, right):
    return all(a <= b for a, b in zip(left, right))


def quotient_monomial(numerator, denominator):
    return tuple(a - b for a, b in zip(numerator, denominator))


def monic(poly):
    if not poly:
        return {}
    _, coefficient = leading(poly)
    return clean({m: c / coefficient for m, c in poly.items()})


def remainder(poly, basis):
    current = dict(poly)
    result = {}
    while current:
        lm, lc = leading(current)
        for divisor in basis:
            dm, dc = leading(divisor)
            if divides(dm, lm):
                factor = monomial_poly(quotient_monomial(lm, dm), lc / dc)
                current = add(current, multiply(factor, divisor), -1)
                break
        else:
            term = monomial_poly(lm, lc)
            result = add(result, term)
            current = add(current, term, -1)
    return clean(result)


def s_polynomial(left, right):
    lm, lc = leading(left)
    rm, rc = leading(right)
    lcm = tuple(max(a, b) for a, b in zip(lm, rm))
    first = multiply(monomial_poly(quotient_monomial(lcm, lm), 1 / lc), left)
    second = multiply(monomial_poly(quotient_monomial(lcm, rm), 1 / rc), right)
    return add(first, second, -1)


def groebner(generators):
    basis = []
    for generator in generators:
        reduced = remainder(generator, basis)
        if reduced:
            candidate = monic(reduced)
            if candidate not in basis:
                basis.append(candidate)
    pairs = {(i, j) for i in range(len(basis)) for j in range(i)}
    while pairs:
        i, j = min(pairs)
        pairs.remove((i, j))
        reduced = remainder(s_polynomial(basis[i], basis[j]), basis)
        if not reduced:
            continue
        candidate = monic(reduced)
        if candidate in basis:
            continue
        index = len(basis)
        basis.append(candidate)
        pairs.update((index, j) for j in range(index))
    reduced_basis = []
    for i, polynomial in enumerate(basis):
        reduced = remainder(polynomial, basis[:i] + basis[i + 1:])
        if reduced:
            candidate = monic(reduced)
            if candidate not in reduced_basis:
                reduced_basis.append(candidate)
    return sorted(reduced_basis, key=lambda polynomial: leading(polynomial)[0],
                  reverse=True)


def var(index, variables=3):
    exponent = [0] * variables
    exponent[index] = 1
    return monomial_poly(exponent)


def const(value, variables=3):
    return monomial_poly((0,) * variables, value)


def power(poly, exponent):
    result = const(1, len(next(iter(poly))))
    for _ in range(exponent):
        result = multiply(result, poly)
    return result


def determinant3(columns):
    variables = len(next(iter(next(entry for column in columns
                                  for entry in column if entry))))
    result = {}
    for permutation in permutations(range(3)):
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(3) for j in range(i + 1, 3))
        term = const(-1 if inversions & 1 else 1, variables)
        for row, column in enumerate(permutation):
            term = multiply(term, columns[column][row])
        result = add(result, term)
    return clean(result)


def cross(left, right):
    return [add(multiply(left[1], right[2]), multiply(left[2], right[1]), -1),
            add(multiply(left[2], right[0]), multiply(left[0], right[2]), -1),
            add(multiply(left[0], right[1]), multiply(left[1], right[0]), -1)]


# Six normalized points on a conic, represented on P^1 as
# infinity, 0, 1, a, b, c.  A chord is represented in Sym^2(P^1).
A, B, C = var(0), var(1), var(2)
P1_POINTS = ((const(1), const(0)),
             (const(0), const(1)),
             (const(1), const(1)),
             (A, const(1)), (B, const(1)), (C, const(1)))


def chord(edge):
    i, j = edge
    si, ti = P1_POINTS[i]
    sj, tj = P1_POINTS[j]
    return [multiply(ti, tj),
            add({}, add(multiply(si, tj), multiply(ti, sj)), -1),
            multiply(si, sj)]


def concurrency(matching):
    assert len(matching) == 3
    return determinant3([chord(edge) for edge in matching])


def center(chord_class):
    assert len(chord_class) >= 2
    return cross(chord(chord_class[0]), chord(chord_class[1]))


def geometry_equations(partition):
    large, small = partition
    classes = list(large) + list(small)
    equations = [concurrency(matching) for matching in large]
    centers = [center(chord_class) for chord_class in classes]
    equations.extend(determinant3([centers[0], centers[1], centers[index]])
                     for index in range(2, len(centers)))
    return [equation for equation in equations if equation]


def polynomial(exponents_and_coefficients):
    return clean({tuple(exponents): Fraction(coefficient)
                  for exponents, coefficient in exponents_and_coefficients})


def assert_in_ideal(target, basis):
    assert not remainder(target, basis), target


# ---------------------------------------------------------------------------
# Chord-class combinatorics.


def perfect_matchings():
    result = []

    def recurse(remaining, chosen):
        if not remaining:
            result.append(tuple(sorted(chosen)))
            return
        first = min(remaining)
        for second in sorted(remaining - {first}):
            recurse(remaining - {first, second},
                    chosen + [tuple(sorted((first, second)))])

    recurse(set(VERTICES), [])
    return sorted(set(result))


PERFECT_MATCHINGS = perfect_matchings()


def edge_image(edge, permutation):
    return tuple(sorted((permutation[edge[0]], permutation[edge[1]])))


def matching_image(matching, permutation):
    return tuple(sorted(edge_image(edge, permutation) for edge in matching))


def partition_image(partition, permutation):
    return tuple(tuple(sorted(matching_image(chord_class, permutation)
                              for chord_class in half))
                 for half in partition)


def canonical_partition(partition):
    return min(partition_image(partition, permutation)
               for permutation in permutations(VERTICES))


def rectangle_tables():
    types = tuple(product(range(1, 4), repeat=2))
    solutions = []

    def recurse(index, remaining_a, remaining_b, remaining_blocks, counts):
        if index == len(types):
            if (remaining_a, remaining_b, remaining_blocks) == (0, 0, 0):
                solutions.append(tuple(counts))
            return
        a_size, b_size = types[index]
        maximum = min(remaining_a // a_size, remaining_b // b_size,
                      remaining_blocks // (a_size * b_size))
        for count in range(maximum + 1):
            counts.append(count)
            recurse(index + 1, remaining_a - count * a_size,
                    remaining_b - count * b_size,
                    remaining_blocks - count * a_size * b_size, counts)
            counts.pop()

    recurse(0, 15, 15, 39, [])
    return types, solutions


def partition_orbits_table_one():
    # Table one: 3 disjoint perfect matchings and 3 disjoint two-edge
    # matchings partition all 15 edges.
    two_matchings = [tuple(sorted(pair)) for pair in combinations(EDGES, 2)
                     if len(set(pair[0] + pair[1])) == 4]
    raw = set()
    for large in combinations(PERFECT_MATCHINGS, 3):
        used_large = set().union(*(set(matching) for matching in large))
        if sum(len(matching) for matching in large) != len(used_large):
            continue
        remaining = [edge for edge in EDGES if edge not in used_large]
        available_small = [matching for matching in two_matchings
                           if set(matching) <= set(remaining)]
        for small in combinations(available_small, 3):
            used_small = set().union(*(set(matching) for matching in small))
            if len(used_small) == 6 and sum(map(len, small)) == 6:
                raw.add((tuple(sorted(large)), tuple(sorted(small))))
    orbits = sorted({canonical_partition(partition) for partition in raw})
    return raw, orbits


def audit_chord_geometry():
    types, tables = rectangle_tables()
    decoded = [[(types[index], count) for index, count in enumerate(table)
                if count] for table in tables]
    expected = [
        [((2, 2), 3), ((3, 3), 3)],
        [((2, 1), 1), ((2, 2), 1), ((2, 3), 1), ((3, 3), 3)],
        [((1, 2), 1), ((2, 2), 1), ((3, 2), 1), ((3, 3), 3)],
        [((1, 1), 3), ((3, 3), 4)],
    ]
    assert decoded == expected

    # The last three tables require four edge-disjoint perfect matchings on at
    # least one carrier.  There is one S6-orbit of such four-tuples.
    four_sets = [subset for subset in combinations(PERFECT_MATCHINGS, 4)
                 if len(set().union(*(set(matching) for matching in subset))) == 12]
    four_orbits = sorted({min(tuple(sorted(matching_image(matching, permutation)
                                        for matching in subset))
                             for permutation in permutations(VERTICES))
                          for subset in four_sets})
    assert len(four_orbits) == 1
    four_basis = groebner([concurrency(matching) for matching in four_orbits[0]])
    # Consequences a=c, b=c, c(c-1)=0: normalized six points collide.
    assert_in_ideal(add(A, C, -1), four_basis)
    assert_in_ideal(add(B, C, -1), four_basis)
    assert_in_ideal(multiply(C, add(C, const(1), -1)), four_basis)

    raw, orbits = partition_orbits_table_one()
    assert len(raw) == 360
    assert len(orbits) == 4

    valid = []
    for index, partition in enumerate(orbits):
        basis = groebner(geometry_equations(partition))
        if index in (0, 1):
            assert_in_ideal(add(A, C, -1), basis)
            assert_in_ideal(add(B, add(power(C, 2), multiply(C, const(2)), -1)), basis)
            assert_in_ideal(multiply(C, power(add(C, const(1), -1), 2)), basis)
        elif index == 2:
            assert_in_ideal(add(A, power(C, 2), -1), basis)
            assert_in_ideal(add(B, C, -1), basis)
            assert_in_ideal(multiply(power(C, 2), add(C, const(1), -1)), basis)
        else:
            assert index == 3
            first = add(multiply(A, const(3)),
                        add(multiply(power(C, 3), const(2)),
                            multiply(power(C, 2), const(5)), -1))
            second = add(multiply(B, const(3)),
                         add(power(C, 3),
                             add(power(C, 2), multiply(C, const(3))), -1))
            third = multiply(power(C, 2),
                             multiply(add(C, const(1), -1),
                                      add(C, const(2), -1)))
            assert_in_ideal(first, basis)
            assert_in_ideal(second, basis)
            assert_in_ideal(third, basis)
            assignment = (Fraction(4, 3), Fraction(2, 3), Fraction(2))
            # Evaluate every determinant equation at the unique admissible root.
            for equation in geometry_equations(partition):
                value = Fraction(0)
                for monomial, coefficient in equation.items():
                    term = coefficient
                    for coordinate_value, exponent in zip(assignment, monomial):
                        term *= coordinate_value ** exponent
                    value += term
                assert value == 0
            valid.append(partition)
    assert len(valid) == 1
    print("rectangle_tables=4 four_matching_orbits=1 table1_partitions=360 "
          "table1_orbits=4 admissible_carrier_types=1 VERIFIED")
    return valid[0]


# ---------------------------------------------------------------------------
# All 36 carrier gluings and their line layers.


def mask(points):
    return sum(1 << point for point in points)


def build_block_system(carrier_partition, large_permutation, small_permutation):
    large, small = carrier_partition
    other = ([large[index] for index in large_permutation] +
             [small[index] for index in small_permutation])
    classes = list(large) + list(small)
    blocks = [mask(range(6)), mask(range(6, 12))]
    for left_class, right_class in zip(classes, other):
        shifted = [tuple(point + 6 for point in edge) for edge in right_class]
        for left_edge in left_class:
            for right_edge in shifted:
                blocks.append(mask(left_edge + right_edge))
    for triple in combinations(range(12), 3):
        triple_mask = mask(triple)
        if not any(triple_mask & block == triple_mask for block in blocks):
            blocks.append(triple_mask)
    assert len(blocks) == 65
    assert {size: sum(block.bit_count() == size for block in blocks)
            for size in range(3, 7)} == {3: 24, 4: 39, 5: 0, 6: 2}
    return blocks


def maximum_line_cliques(blocks):
    count = len(blocks)
    adjacency = [0] * count
    for left, right in combinations(range(count), 2):
        if (blocks[left] & blocks[right]).bit_count() <= 1:
            adjacency[left] |= 1 << right
            adjacency[right] |= 1 << left

    best = 0
    witnesses = set()

    def color_order(candidates):
        order = []
        bounds = []
        color = 0
        remaining = candidates
        while remaining:
            color += 1
            independent_candidates = remaining
            while independent_candidates:
                bit = independent_candidates & -independent_candidates
                vertex = bit.bit_length() - 1
                order.append(vertex)
                bounds.append(color)
                remaining ^= bit
                independent_candidates ^= bit
                independent_candidates &= ~adjacency[vertex]
        return order, bounds

    def recurse(candidates, chosen):
        nonlocal best, witnesses
        if not candidates:
            size = len(chosen)
            witness = tuple(sorted(chosen))
            if size > best:
                best = size
                witnesses = {witness}
            elif size == best:
                witnesses.add(witness)
            return
        order, bounds = color_order(candidates)
        for index in range(len(order) - 1, -1, -1):
            if len(chosen) + bounds[index] < best:
                return
            vertex = order[index]
            bit = 1 << vertex
            if not candidates & bit:
                continue
            recurse(candidates & adjacency[vertex], chosen + [vertex])
            candidates ^= bit

    recurse((1 << count) - 1, [])
    return best, witnesses


REPRESENTATIVE_LAYER = tuple(sorted(
    (3120, 325, 650, 1033, 529, 2177, 2054, 290, 1090, 164, 1540,
     88, 2312, 400, 608)))

# Each key is an exact line layer; its point permutation sends it to the
# representative.  These are independently checked below, not trusted as an
# isomorphism claim.
LAYER_MAPS = {
    tuple(sorted((88,164,290,325,400,529,608,650,1033,1090,1540,2054,2177,2312,3120))):
        (0,1,2,3,4,5,6,7,8,9,10,11),
    tuple(sorted((98,145,280,325,416,548,592,650,1030,1096,1537,2057,2180,2306,3120))):
        (0,1,2,3,4,5,8,9,6,7,11,10),
    tuple(sorted((81,162,292,330,400,536,608,645,1033,1092,1538,2054,2184,2305,3120))):
        (0,1,2,3,4,5,9,8,7,6,10,11),
    tuple(sorted((100,152,273,330,416,546,592,645,1030,1089,1544,2057,2178,2308,3120))):
        (0,1,2,3,4,5,7,6,9,8,11,10),
    tuple(sorted((73,164,262,368,385,529,580,650,1048,1090,1568,2082,2192,2312,3077))):
        (0,1,2,3,4,5,10,7,11,9,6,8),
    tuple(sorted((70,145,265,368,388,548,577,650,1058,1096,1552,2072,2208,2306,3077))):
        (0,1,2,3,4,5,11,9,10,7,8,6),
    tuple(sorted((73,162,262,368,392,536,578,645,1041,1092,1568,2084,2192,2305,3082))):
        (0,1,2,3,4,5,10,8,11,6,9,7),
    tuple(sorted((70,152,265,368,386,546,584,645,1060,1089,1552,2065,2208,2308,3082))):
        (0,1,2,3,4,5,11,6,10,8,7,9),
    tuple(sorted((100,137,273,330,388,518,577,688,1058,1104,1544,2072,2178,2336,3077))):
        (0,1,2,3,4,5,7,10,9,11,8,6),
    tuple(sorted((81,134,292,330,385,521,580,688,1048,1120,1538,2082,2184,2320,3077))):
        (0,1,2,3,4,5,9,11,7,10,6,8),
    tuple(sorted((98,137,280,325,386,518,584,688,1060,1104,1537,2065,2180,2336,3082))):
        (0,1,2,3,4,5,8,10,6,11,7,9),
    tuple(sorted((88,134,290,325,392,521,578,688,1041,1120,1540,2084,2177,2320,3082))):
        (0,1,2,3,4,5,6,11,8,10,9,7),
}


def transform_mask(block, permutation):
    return sum(1 << permutation[point]
               for point in range(12) if block >> point & 1)


def audit_gluings(carrier_partition):
    statistics = {}
    layers = set()
    for large_permutation in permutations(range(3)):
        for small_permutation in permutations(range(3)):
            blocks = build_block_system(carrier_partition,
                                        large_permutation, small_permutation)
            maximum, witnesses = maximum_line_cliques(blocks)
            statistics[(maximum, len(witnesses))] = \
                statistics.get((maximum, len(witnesses)), 0) + 1
            if maximum >= 15:
                assert maximum == 15
                for witness in witnesses:
                    layers.add(tuple(sorted(blocks[index] for index in witness)))
    assert statistics == {(15, 2): 6, (13, 2): 18, (12, 2): 12}
    assert layers == set(LAYER_MAPS)
    for layer, permutation in LAYER_MAPS.items():
        assert sorted(permutation) == list(range(12))
        assert tuple(sorted(transform_mask(block, permutation) for block in layer)) \
            == REPRESENTATIVE_LAYER
    print("gluings=36 max15=6 max13=18 max12=12 line_layers=12 "
          "line_layer_orbits=1 VERIFIED")


# ---------------------------------------------------------------------------
# Final real-line obstruction for the representative 15-line arrangement.


def sturm_remainder(dividend, divisor):
    dividend = [Fraction(value) for value in dividend]
    divisor = [Fraction(value) for value in divisor]
    while dividend and dividend[-1] == 0:
        dividend.pop()
    while divisor and divisor[-1] == 0:
        divisor.pop()
    while len(dividend) >= len(divisor):
        factor = dividend[-1] / divisor[-1]
        shift = len(dividend) - len(divisor)
        for index, coefficient in enumerate(divisor):
            dividend[index + shift] -= factor * coefficient
        while dividend and dividend[-1] == 0:
            dividend.pop()
    return dividend


def derivative(poly):
    return [Fraction(index) * poly[index] for index in range(1, len(poly))]


def sturm_sequence(poly):
    sequence = [[Fraction(value) for value in poly], derivative(poly)]
    while len(sequence[-1]) > 1:
        remainder_poly = sturm_remainder(sequence[-2], sequence[-1])
        sequence.append([-value for value in remainder_poly])
    return sequence


def sign_at_infinity(poly, positive):
    leading_coefficient = poly[-1]
    degree = len(poly) - 1
    sign = 1 if leading_coefficient > 0 else -1
    return sign if positive or degree % 2 == 0 else -sign


def sign_variations(signs):
    return sum(left != right for left, right in zip(signs, signs[1:]))


def audit_final_line_obstruction():
    # The following supports are all present in the representative line layer:
    names = {
        "45AB": 3120, "1379": 650, "03A": 1033, "049": 529,
        "158": 290, "29A": 1090, "38B": 2312, "478": 400,
    }
    assert set(names.values()) <= set(REPRESENTATIVE_LAYER)

    # Normalize points 0,2,7 to the coordinate vertices and point 9 to
    # (1,1,1).  The eight displayed collinearities give, with
    # t=x8_1, d=x5_2, u=x11_2, x=x10_1, v=x3_2:
    #   x1_1=x3_1=x10_2=1,
    #   x4_1=x4_2=t, x1_2=u,
    #   u=d(1-t)=t(1-d), hence d=t and u=t(1-t),
    #   xt=1-u, xv=1, vt=u(t-1).
    # Multiplying the last equality by x and then t yields
    #   t^2=u(1-u)(t-1).
    # Substitution factors the result as t*p(t)=0.
    # Every identity below is checked as exact integer polynomial arithmetic.
    # Coefficients are low-to-high.
    t_minus_t2 = [0, 1, -1]
    one_minus_u_after_substitution = [1, -1, 1]
    # t^2 - u(1-u)(t-1) after u=t-t^2.
    def multiply_univariate(left, right):
        result = [Fraction(0)] * (len(left) + len(right) - 1)
        for i, a_value in enumerate(left):
            for j, b_value in enumerate(right):
                result[i + j] += Fraction(a_value) * Fraction(b_value)
        return result

    u = [Fraction(value) for value in t_minus_t2]
    one_minus_u = [Fraction(value) for value in one_minus_u_after_substitution]
    t_minus_one = [Fraction(-1), Fraction(1)]
    product_poly = multiply_univariate(multiply_univariate(u, one_minus_u),
                                       t_minus_one)
    equation = [Fraction(0)] * max(3, len(product_poly))
    equation[2] = 1
    for index, value in enumerate(product_poly):
        equation[index] -= value
    while equation[-1] == 0:
        equation.pop()
    quartic = [1, -2, 4, -3, 1]
    assert equation == [Fraction(0)] + [Fraction(value) for value in quartic]

    # t=0 would add the unlisted collinear triple {0,7,8}; hence t != 0.
    assert mask((0, 7, 8)) not in REPRESENTATIVE_LAYER
    assert not any(mask((0, 7, 8)) & line == mask((0, 7, 8))
                   for line in REPRESENTATIVE_LAYER)

    sequence = sturm_sequence(quartic)
    expected = [
        [Fraction(1), Fraction(-2), Fraction(4), Fraction(-3), Fraction(1)],
        [Fraction(-2), Fraction(8), Fraction(-9), Fraction(4)],
        [Fraction(-5, 8), Fraction(0), Fraction(-5, 16)],
        [Fraction(-16)],
    ]
    assert sequence == expected
    minus_signs = [sign_at_infinity(poly, False) for poly in sequence]
    plus_signs = [sign_at_infinity(poly, True) for poly in sequence]
    assert minus_signs == [1, -1, -1, -1]
    assert plus_signs == [1, 1, -1, -1]
    assert sign_variations(minus_signs) == sign_variations(plus_signs) == 1
    print("representative_line_layer=15 quartic_real_roots=0 VERIFIED")


def main():
    carrier_partition = audit_chord_geometry()
    audit_gluings(carrier_partition)
    audit_final_line_obstruction()
    print("B=65 GEOMETRIC TERMINAL: PASSED")


if __name__ == "__main__":
    main()
