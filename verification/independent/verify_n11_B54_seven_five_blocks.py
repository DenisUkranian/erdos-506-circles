#!/usr/bin/env python3
"""Fresh arithmetic and general 11-line exclusion checks for n11 B54 k=7.

Example:
  python3 verify_n11_B54_seven_five_blocks.py \
    --source ../n12/local/root_allowable.cpp

The source is compiled afresh. No retained negative summary is an input.
"""

from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


@lru_cache(None)
def cyclic_representatives(counts):
    counts = list(counts)
    words = set()
    current = []

    def visit():
        if not any(counts):
            word = tuple(current)
            orbit = []
            for oriented in (word, word[::-1]):
                orbit.extend(oriented[i:] + oriented[:i] for i in range(len(word)))
            words.add(min(orbit))
            return
        for i in range(4):
            if counts[i]:
                counts[i] -= 1
                current.append(i + 1)
                visit()
                current.pop()
                counts[i] += 1

    visit()
    return sorted(words)


def rooted_jobs(t):
    jobs = []
    for a in product(*(range(x + 1) for x in t)):
        if sum((i + 1) * a[i] for i in range(4)) != 10:
            continue
        remaining = tuple(t[i] - a[i] for i in range(4))
        for groups in cyclic_representatives(a):
            initial = sum(comb(g, 2) for g in groups)
            events = sum(comb(i + 2, 2) * remaining[i] for i in range(4))
            require(sum(groups) == 10 and initial + events == 45,
                    "root pair budget")
            jobs.append((groups, remaining))
    require(len(jobs) == len(set(jobs)), "duplicate root jobs")
    return jobs


def arithmetic():
    require(31 + 4 * 16 + 10 * 7 == 165, "triple profile")
    require(31 + 16 + 7 == 54, "block profile")
    require(3 * 31 - 5 * 7 - 33 == 25, "K")
    require(110 + 25 - 9 * 14 == 9, "restored budget")
    budgets = [(e, l4, l5, 9 - 9 * e - 7 * l4 - 16 * l5)
               for e, l4, l5 in product(range(10), repeat=3)
               if 9 * e + 7 * l4 + 16 * l5 <= 9]
    require(budgets == [(0, 0, 0, 9), (0, 1, 0, 2), (1, 0, 0, 0)],
            "line budgets")
    histograms = []
    no_four = []
    one_four = []
    for a0, a1, a2, a3, a4 in product(range(12), repeat=5):
        a5 = 11 - a0 - a1 - a2 - a3 - a4
        if a5 < 0:
            continue
        a = (a0, a1, a2, a3, a4, a5)
        if sum(j * a[j] for j in range(6)) != 35:
            continue
        I = sum(comb(j, 2) * a[j] for j in range(6))
        if I > 42:
            continue
        R = sum(((1 - j) % 3) * a[j] for j in range(6))
        require(6 * a0 + 3 * a1 + a2 + a5 == I - 39, "degree moment identity")
        require(a0 == 0 and R == 9 - 3 * a1 + 3 * a5 and R >= 6,
                "residue lower bound")
        histograms.append((a, I, R))
        if R <= 9:
            require(a3 >= 3, "three degree-three points")
            no_four.append((a, I, R))
        if R - 4 <= 2:
            one_four.append((a, I, R))
    require(len(histograms) == 8 and len(no_four) == 5, "degree census")
    require(one_four == [((0, 1, 0, 6, 4, 0), 42, 6)], "one-four-line equality")
    require(3 * 4 > 9, "no-four-line contradiction from row exclusion")
    require((7 + 3 * 10 + 6 * 3, 7 - 3 - 3) == (55, 1), "row 7,10,3")
    require((4 + 3 * 15 + 6, 4 - 1 - 3) == (55, 0), "row 4,15,1")
    for j in (1, 3, 4):
        difference = (1 - j - 1) % 3 - (1 - j) % 3
        require(difference == (-1 if j == 3 else 2), "four-line degree restriction")
    return {"line_budgets": budgets, "degree_histogram_count": len(histograms),
            "no_four_line_histograms": no_four, "one_four_line_histograms": one_four}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, required=True,
                        help="Corrected generic n12/local/root_allowable.cpp")
    parser.add_argument("--cxx", default="g++")
    args = parser.parse_args()
    source = args.source.resolve()
    require(source.is_file(), f"missing generic source: {source}")
    expected_source = "c72142af7ee744383a9e8c7e08bad92337b570c90e84c1799903ce089caa0429"
    require(hashlib.sha256(source.read_bytes()).hexdigest() == expected_source,
            "generic source does not match the reviewed corrected root_allowable.cpp")
    result = arithmetic()
    expected_counts = {(4, 15, 1, 0): 16, (7, 10, 3, 0): 34}
    rows = []
    with tempfile.TemporaryDirectory(prefix="n11-b54-rooted-") as temp:
        solver = Path(temp) / "root_allowable"
        subprocess.run([args.cxx, "-std=c++17", "-O2", str(source), "-o", str(solver)],
                       check=True, capture_output=True, text=True)
        for row, expected in expected_counts.items():
            jobs = rooted_jobs(row)
            require(len(jobs) == expected, "root domain size")
            nodes = 0
            for groups, remaining in jobs:
                command = [str(solver), "10", ",".join(map(str, groups)),
                           *map(str, remaining)]
                run = subprocess.run(command, capture_output=True, text=True)
                lines = run.stdout.splitlines()
                require(run.returncode == 1 and lines and lines[0].startswith("NO "),
                        f"row {row}, groups {groups}: expected exhaustive NO; "
                        f"rc={run.returncode}, stdout={run.stdout}, stderr={run.stderr}")
                for field in lines[0].split():
                    if field.startswith("nodes="):
                        nodes += int(field.split("=", 1)[1])
            rows.append({"row": row, "root_jobs": len(jobs),
                         "negative_jobs": len(jobs), "total_nodes": nodes})
    result.update({"status": "PASS", "general_line_exclusions": rows,
                   "generic_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                   "uses_retained_NO_summaries": False,
                   "uses_n12_theorem": False,
                   "uses_archived_n11_orbit_census": False})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
