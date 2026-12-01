#!/usr/bin/env python3
"""Correct cumulative line_nodes bookkeeping in two legacy 64-bit terminals.

Only the per-query statistics counter is reset. The search, decisions and
family counts are unchanged. A retained positive full-family case is replayed.
"""
import argparse
import difflib
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workdir", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True, help="previous fail-closed build directory")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    work, build, output = args.workdir.resolve(), args.build.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(build / "b81_input_checks.hpp", output / "b81_input_checks.hpp")
    records, patches = [], []
    for name in ["k12_64", "k13"]:
        source = build / (name + ".cpp")
        old = source.read_text()
        needle = "target=need; if(need<=0)return true;"
        assert old.count(needle) == 1
        new = old.replace(needle, "target=need; nodes=0; if(need<=0)return true;", 1)
        target = output / (name + ".cpp")
        target.write_text(new)
        patches.extend(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                          fromfile="before/" + name + ".cpp", tofile="after/" + name + ".cpp"))
        command = ["g++", "-O3", "-std=c++20", str(target), "-o", str(output / name)]
        compiled = subprocess.run(command, text=True, capture_output=True)
        (output / ("compile-" + name + ".log")).write_text(compiled.stdout + compiled.stderr)
        assert compiled.returncode == 0
        records.append({"name": name, "before_sha256": sha(source), "after_sha256": sha(target),
                        "compile_command": command, "compile_returncode": compiled.returncode})
    root = work / "fresh/B81"
    k13 = next((root / "nested").rglob("verify_k13_corrected.cpp")).parent
    candidates = re.findall(r"^system=(\d+) .*? full=(\d+) .*?$", (k13 / "CORRECTED_K13_AUDIT.log").read_text(), re.M)
    number = next(int(index) for index, count in candidates if int(count) > 0)
    rows = [line for line in (k13 / "k13_all_five_systems.txt").read_text().splitlines() if line.strip()]
    fixture = output / "k13-positive-full-family.txt"
    fixture.write_text(rows[number-1] + "\n")
    allowed = root / "lower/allowed214.tsv"
    summaries = []
    for label, executable in [("before", build / "k13"), ("after", output / "k13")]:
        command = [str(executable), str(allowed), str(fixture), str(output / (label + ".witness"))]
        result = subprocess.run(command, text=True, capture_output=True, timeout=600)
        (output / (label + ".stdout")).write_text(result.stdout)
        (output / (label + ".stderr")).write_text(result.stderr)
        assert result.returncode == 0
        match = re.search(r"^FINAL systems=(\d+) line21_survivors=(\d+) nodes=(\d+) full_four_families=(\d+) line_tests=(\d+) line_nodes=(\d+)$", result.stdout, re.M)
        assert match
        values = list(map(int, match.groups()))
        assert values[0] == 1 and values[1] == 0 and values[3] > 0
        summaries.append({"label": label, "command": command, "returncode": result.returncode,
                          "final_counts": values, "stdout_sha256": sha(output / (label + ".stdout"))})
    before, after = [row["final_counts"] for row in summaries]
    assert before[:5] == after[:5] and 0 < after[5] < before[5]
    assert (output / "before.witness").read_bytes() == (output / "after.witness").read_bytes()
    (output / "node-counter-only.patch").write_text("".join(patches))
    result = {"status": "PASSED", "search_logic_changed": False,
              "correction": "Reset Clique21.nodes at the start of each independent run query",
              "retained_positive_system_index": number, "fixture_sha256": sha(fixture),
              "sources": records, "runs": summaries}
    (output / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print("B81_NODE_COUNTER_CORRECTION=PASSED")


if __name__ == "__main__":
    main()
