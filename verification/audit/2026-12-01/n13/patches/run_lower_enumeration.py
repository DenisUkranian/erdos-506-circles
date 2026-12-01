#!/usr/bin/env python3
"""Portable, explicitly fresh B81 k=7..10 family regeneration.

This replacement never reads retained case JSON. Negative pair slack is an
arithmetic exclusion; a crashed, timed-out, or malformed run is a failure.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

if not __debug__:
    raise SystemExit('Optimized Python execution is unsupported')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def read_table(path, k):
    lines = [line.split() for line in path.read_text().splitlines() if line.strip()]
    expected = ["n", "b3", "b4", "b5", "b6", "rep"] + ["d" + str(i) for i in range(13)]
    if not lines or lines[0] != expected:
        raise ValueError(f"Invalid table header: {path}")
    rows = []
    for line in lines[1:]:
        values = tuple(map(int, line))
        if len(values) != 19 or values[:6] != (13, 18 + 2*k, 62 - 3*k, k, 1, 0):
            raise ValueError(f"Invalid profile row: {path}")
        degrees = values[6:]
        if any(x < 0 or x > k for x in degrees) or sum(degrees) != 5*k:
            raise ValueError(f"Invalid degree vector: {path}")
        rows.append(degrees)
    if not rows or len(rows) != len(set(rows)):
        raise ValueError(f"Empty or duplicate degree table: {path}")
    return rows


def validate_family(family, k, degrees):
    if len(family) != k or len(set(family)) != k:
        return False
    if not all(0 < block < 8192 and block.bit_count() == 5 and (block & 63).bit_count() <= 2
               for block in family):
        return False
    if any((family[i] & family[j]).bit_count() > 2 for i in range(k) for j in range(i)):
        return False
    return tuple(sum((block >> p) & 1 for block in family) for p in range(13)) == degrees


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="required: ignore all retained case JSON")
    parser.add_argument("--engine", type=Path, required=True, help="compiled hfirst5_enumerate executable")
    parser.add_argument("--tables", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=3600)
    parser.add_argument("--k", type=int, choices=[7, 8, 9, 10], action="append")
    args = parser.parse_args()
    if not args.fresh:
        parser.error("--fresh is required; retained case JSON is never accepted as a fresh search")
    if args.workers < 1 or args.timeout <= 0:
        parser.error("workers and timeout must be positive")
    engine = args.engine.resolve()
    if not engine.is_file() or not os.access(engine, os.X_OK):
        parser.error("--engine must name an existing executable")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    selected = sorted(set(args.k or [7, 8, 9, 10]))
    tables = []
    tasks = []
    for k in selected:
        path = args.tables.resolve() / f"B81_k{k}_sym.tsv"
        rows = read_table(path, k)
        tables.append({"k": k, "path": str(path), "sha256": sha(path), "rows": len(rows)})
        tasks += [(k, i, degree) for i, degree in enumerate(rows, 1)]

    def one(task):
        k, i, degree = task
        folder = output / f"k{k}"
        folder.mkdir(exist_ok=True)
        system_path = folder / f"case_{i:03d}.systems"
        log_path = folder / f"case_{i:03d}.log"
        json_path = folder / f"case_{i:03d}.json"
        # A stale family file must not survive a failed fresh invocation.
        system_path.unlink(missing_ok=True)
        record = {"k": k, "case": i, "degree": degree, "fresh": True,
                  "engine_sha256": sha(engine), "systems": 0}
        slack = k*(k-1) - sum(d*(d-1)//2 for d in degree)
        record["pair_slack"] = slack
        if slack < 0:
            record.update(status="EXCLUDED_PAIR_SLACK", passed=True, returncode=None, seconds=0)
            log_path.write_text(f"ARITHMETIC_EXCLUSION pair_slack={slack}\n")
            system_path.write_text("")
        else:
            command = [str(engine), str(k), ",".join(map(str, degree)), str(system_path)]
            record["command"] = command
            started = time.time()
            try:
                with log_path.open("w") as stream:
                    process = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT,
                                             timeout=args.timeout)
                record["returncode"] = process.returncode
            except subprocess.TimeoutExpired:
                record["returncode"] = 124
            record["seconds"] = round(time.time() - started, 6)
            text = log_path.read_text()
            matches = re.findall(r"^slack=(\d+) hpatterns=(\d+) hcanonical=(\d+) onodes=(\d+) raw=(\d+) systems=(\d+)$",
                                 text, re.M)
            try:
                families = [tuple(map(int, line.split())) for line in system_path.read_text().splitlines()
                            if line.strip()]
            except (OSError, ValueError):
                families = None
            passed = (record["returncode"] == 0 and len(matches) == 1 and families is not None
                      and int(matches[0][0]) == slack and int(matches[0][5]) == len(families)
                      and len(families) == len(set(families))
                      and all(validate_family(family, k, degree) for family in families))
            record.update(passed=passed, status="DONE" if passed else "FAILED",
                          systems=len(families) if families is not None else 0)
        record["log_sha256"] = sha(log_path)
        record["system_sha256"] = sha(system_path) if system_path.exists() else None
        save(json_path, record)
        return record

    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as executor:
        for record in executor.map(one, tasks):
            results.append(record)
            print(json.dumps(record, sort_keys=True), flush=True)
    summaries = []
    expected = {7: 0, 8: 0, 9: 384, 10: 35326}
    for k in selected:
        cases = [record for record in results if record["k"] == k]
        families = []
        for record in cases:
            path = output / f"k{k}/case_{record['case']:03d}.systems"
            if record["passed"] and path.exists():
                families += [tuple(map(int, line.split())) for line in path.read_text().splitlines()
                             if line.strip()]
        passed = (all(record["passed"] for record in cases) and len(families) == expected[k]
                  and len(set(families)) == len(families))
        summary = {"k": k, "fresh": True, "passed": passed, "cases": len(cases),
                   "arithmetic_exclusions": sum(record["status"] == "EXCLUDED_PAIR_SLACK" for record in cases),
                   "systems": len(families), "expected_systems": expected[k]}
        if passed:
            (output / f"k{k}_all_systems.txt").write_text(
                "".join(" ".join(map(str, family)) + "\n" for family in sorted(families)))
        save(output / f"k{k}/SUMMARY.json", summary)
        summaries.append(summary)
    result = {"status": "PASSED" if all(row["passed"] for row in summaries) else "FAILED",
              "fresh": True, "cached_json_read": False, "engine": str(engine),
              "engine_sha256": sha(engine), "tables": tables, "summaries": summaries}
    save(output / "summary.json", result)
    print("B81_LOWER_FRESH=" + result["status"], flush=True)
    return 0 if result["status"] == "PASSED" else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError) as error:
        raise SystemExit("INPUT_VALIDATION=FAILED " + str(error))
