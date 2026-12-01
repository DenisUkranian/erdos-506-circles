#!/usr/bin/env python3
"""Regenerate and check the complete n11 B49--B54 global profile domain.

The canonical phase-1 script checked B48/B49 explicitly but did not compare
the complete later domain to the profiles used by its terminal arguments.
This wrapper authenticates that same generator, removes the geometrically
excluded (9,2,5,0) local row, and checks every resulting profile through B54.
It does not replace the geometric proofs or the terminal searches.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import time


SOURCE_SHA256 = "889504bea4f3f978b7c111b79cd20eb3b486b8e5c80d7a9674dd1a9ca7aa97bc"
EXPECTED = {
    49: [(21, 26, 0, 2), (23, 23, 1, 2), (25, 20, 2, 2)],
    50: [(21, 26, 2, 1), (23, 23, 3, 1), (25, 20, 4, 1),
         (27, 17, 5, 1), (29, 14, 6, 1)],
    51: [(23, 23, 5, 0), (25, 20, 6, 0), (27, 17, 7, 0), (29, 14, 8, 0)],
    52: [(25, 25, 0, 2), (27, 22, 1, 2), (29, 19, 2, 2),
         (31, 16, 3, 2), (33, 13, 4, 2), (35, 10, 5, 2)],
    53: [(21, 31, 0, 1), (23, 28, 1, 1), (25, 25, 2, 1),
         (27, 22, 3, 1), (29, 19, 4, 1), (31, 16, 5, 1),
         (33, 13, 6, 1), (35, 10, 7, 1)],
    54: [(23, 28, 3, 0), (25, 25, 4, 0), (27, 22, 5, 0),
         (29, 19, 6, 0), (31, 16, 7, 0), (33, 13, 8, 0),
         (33, 18, 0, 3), (35, 10, 9, 0), (35, 15, 1, 3), (37, 12, 2, 3)],
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--json", type=Path, required=True)
    args = parser.parse_args()
    require(not sys.flags.optimize, "Run without Python -O/-OO")
    require(not args.json.exists(), "Result path must be new")
    source = args.source.resolve()
    require(hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA256,
            "Canonical n11 frontier source SHA-256 mismatch")
    spec = importlib.util.spec_from_file_location("canonical_n11_frontier", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    started = time.monotonic()
    module.audit_exception_9250()
    local = [row for row in module.LOCAL if row[:4] != module.EXCEPTION]
    require(len(local) == 88, "Unexpected reduced local domain")
    profiles = module.global_profiles(local)
    require(profiles and min(row[-1] for row in profiles) == 49,
            "An additional global profile below B49 survives")
    observed = {level: sorted(row[:4] for row in profiles if row[-1] == level)
                for level in EXPECTED}
    require(observed == EXPECTED, "Regenerated profile domain differs from terminal coverage")
    report = {"status": "PASSED", "source_sha256": SOURCE_SHA256,
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "local_rows": len(local), "minimum_B": 49,
              "profiles": observed, "counts": {level: len(rows) for level, rows in observed.items()},
              "seconds": time.monotonic() - started,
              "scope": "Complete global-profile generation through B54; geometric exclusions and terminal arguments remain separate."}
    args.json.parent.mkdir(parents=True, exist_ok=True)
    with args.json.open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print("N11_GLOBAL_FRONTIER_COVERAGE=PASSED B49_B54=3,5,4,6,8,10")


if __name__ == "__main__":
    main()
