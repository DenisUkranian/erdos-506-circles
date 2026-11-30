#!/usr/bin/env python3
"""Exact rational 12-point construction with 51 proper circles and 5 rich lines."""
from fractions import Fraction as F
from itertools import combinations

directions = [(F(1), F(0)), (F(0), F(1)), (F(3, 5), F(4, 5)),
              (F(4, 5), F(3, 5)), (F(5, 13), F(12, 13))]
points = [(F(0), F(0))]
for x, y in directions:
    points.extend([(x, y), (-x, -y)])
points.append((F(12, 13), F(5, 13)))
if len(set(points)) != 12:
    raise RuntimeError('Construction points must be distinct')

circles = set()
lines = set()
for i, j, k in combinations(range(12), 3):
    x1, y1 = points[i]; x2, y2 = points[j]; x3, y3 = points[k]
    a, b, c, d = x2-x1, y2-y1, x3-x1, y3-y1
    determinant = a*d-b*c
    if determinant == 0:
        members = frozenset(t for t, (x, y) in enumerate(points)
                            if a*(y-y1)-b*(x-x1) == 0)
        lines.add(members)
    else:
        e = (x2*x2+y2*y2-x1*x1-y1*y1)/2
        f = (x3*x3+y3*y3-x1*x1-y1*y1)/2
        cx, cy = (e*d-b*f)/determinant, (a*f-e*c)/determinant
        radius2 = (x1-cx)**2+(y1-cy)**2
        circles.add((cx, cy, radius2))
if len(circles) != 51 or len(lines) != 5:
    raise RuntimeError(('Unexpected construction counts', len(circles), len(lines)))
if any(len(line) == 12 for line in lines):
    raise RuntimeError('Construction is collinear')
if any(all((x-cx)**2+(y-cy)**2 == radius2 for x, y in points)
       for cx, cy, radius2 in circles):
    raise RuntimeError('Construction is concyclic')
print('N12_UPPER_BOUND=PASSED distinct_points=12 proper_circles=51 rich_lines=5 exact_rational_arithmetic=1')
