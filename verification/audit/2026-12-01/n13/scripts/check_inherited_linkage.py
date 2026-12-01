#!/usr/bin/env python3
"""Link all B80 rational-certificate residuals to the actual exact-search input."""
import csv
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")

work = Path(__file__).resolve().parents[1]
source = work / "fresh/B80/inherited_v57"
certificate = source / "n13_B80_two6_grouped_farkas.json"
table = source / "n13_B80_two6_exact_cases.tsv"
data = json.loads(certificate.read_text())
uncovered = [
    (int(row["k"]), int(row["intersection"]), *map(int, row["degrees"]))
    for row in data["uncovered"]
]
with table.open() as stream:
    rows = csv.reader(stream, delimiter="\t")
    header = next(rows)
    cases = [tuple(map(int, row)) for row in rows if row]
assert header == ["k", "intersection"] + ["d" + str(i) for i in range(13)]
assert len(uncovered) == len(set(uncovered)) == len(cases) == len(set(cases)) == 135
assert set(uncovered) == set(cases)
assert data["k_values"] == [13, 14, 15, 16]
assert all(
    len(row) == 15
    and 13 <= row[0] <= 16
    and 0 <= row[1] <= 2
    and sum(row[2:]) == 5 * row[0]
    for row in uncovered
)
result = {
    "status": "PASSED",
    "certificate_uncovered_rows": len(uncovered),
    "exact_search_tsv_rows": len(cases),
    "duplicate_free": True,
    "sets_equal": True,
    "sources": [
        {"path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        for path in (certificate, table)
    ],
    "reason": "Every uncovered exact-rational certificate row, including deliberately redundant rows, is present exactly once in the residual-search input.",
}
destination = work / "results/B80/inherited-input-linkage.json"
destination.parent.mkdir(parents=True, exist_ok=True)
destination.write_text(json.dumps(result, indent=2) + "\n")
print("B80_INHERITED_INPUT_LINKAGE=PASSED rows=135")
