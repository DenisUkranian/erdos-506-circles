#!/usr/bin/env python3
"""Regression checks for strict B81 input wrappers and the fresh lower runner.

Positive terminal fixtures are one authenticated retained family per engine;
the exhaustive new regeneration is recorded separately in results/B81.
"""
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import time
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workdir", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    work, build, output = args.workdir.resolve(), args.build.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    root = work / "fresh/B81"
    allowed = root / "lower/allowed214.tsv"
    k11 = next((root / "nested").rglob("verify_B81_fixed_five_line21_128.cpp")).parent
    k12 = next((root / "nested").rglob("verify_B81_fixed_five_line21.cpp")).parent
    k13 = next((root / "nested").rglob("verify_k13_corrected.cpp")).parent
    records = []

    def run(name, command, inputs=()):
        started = time.time()
        completed = subprocess.run(list(map(str, command)), text=True, capture_output=True, timeout=600)
        stdout, stderr = output / (name + ".stdout"), output / (name + ".stderr")
        stdout.write_text(completed.stdout)
        stderr.write_text(completed.stderr)
        record = {"name": name, "command": list(map(str, command)), "returncode": completed.returncode,
                  "seconds": round(time.time()-started, 3), "stdout": str(stdout), "stderr": str(stderr),
                  "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr),
                  "inputs": [{"path": str(path), "sha256": sha(path)} for path in inputs]}
        records.append(record)
        (output / "progress.json").write_text(json.dumps(records, indent=2) + "\n")
        return completed

    # The original k12 executable is not used by the new all-k replay, which uses
    # the larger 128-bit engine for k11 and k12. Compile it for this wrapper test.
    original12 = output / "original-k12"
    result = run("compile-original-k12", ["g++", "-O3", "-std=c++20",
                                         k12 / "verify_B81_fixed_five_line21.cpp", "-o", original12],
                 [k12 / "verify_B81_fixed_five_line21.cpp"])
    assert result.returncode == 0
    specs = [
        ("dynamic", 9, work / "results/B81/terminal_dynamic", root / "lower/k9_all_systems.txt"),
        ("k11_128", 11, work / "results/B81/terminal128", k11 / "k11_all_systems.txt"),
        ("k12_64", 12, original12, k12 / "k12_all_systems.txt"),
        ("k13", 13, work / "results/B81/terminal13", k13 / "k13_all_five_systems.txt"),
    ]
    empty = output / "empty.txt"
    empty.write_text("")
    bad_allowed = output / "bad-allowed.txt"
    bad_allowed.write_text(allowed.read_text().replace(" ", " bad ", 1) if " " in allowed.read_text()
                           else "not-an-integer\n" + allowed.read_text())
    duplicate_allowed = output / "duplicate-allowed.txt"
    allowed_rows = allowed.read_text().splitlines()
    duplicate_allowed.write_text("\n".join(allowed_rows[:-1] + allowed_rows[:1]) + "\n")
    negative_count = positive_count = 0

    for name, k, original, retained in specs:
        executable = build / name
        fixture = output / (name + "-valid.txt")
        line = next(line for line in retained.read_text().splitlines() if line.strip())
        fixture.write_text(line + "\n")
        tokens = line.split()
        assert len(tokens) == k

        def command(exe, local, families, witness):
            prefix = [exe] if k == 13 else [exe, str(18 + 2*k), str(62 - 3*k), str(k)]
            return prefix + [local, families, witness]

        original_witness, new_witness = output / (name + "-original.witness"), output / (name + "-checked.witness")
        baseline = run(name + "-positive-original", command(original, allowed, fixture, original_witness),
                       [original, allowed, fixture])
        checked = run(name + "-positive-checked", command(executable, allowed, fixture, new_witness),
                      [executable, allowed, fixture])
        assert baseline.returncode == checked.returncode == 0, name
        assert baseline.stdout == checked.stdout, name
        assert original_witness.read_bytes() == new_witness.read_bytes(), name
        assert "INPUT_VALIDATION=PASSED systems=1" in checked.stderr, name
        positive_count += 1

        malformed = output / (name + "-malformed.txt")
        malformed.write_text(" ".join(tokens[:-1] + ["bad"]) + "\n")
        wrong_mask = output / (name + "-wrong-mask.txt")
        wrong_mask.write_text(" ".join(["0"] + tokens[1:]) + "\n")
        repeated_block = output / (name + "-repeated-block.txt")
        repeated_block.write_text(" ".join([tokens[0]]*k) + "\n")
        duplicated = output / (name + "-duplicate-family.txt")
        duplicated.write_text((line + "\n")*2)
        target = output / (name + "-bad.witness")
        cases = [
            ("missing-local", output / "missing-local.tsv", fixture, target),
            ("empty-local", empty, fixture, target),
            ("malformed-local", bad_allowed, fixture, target),
            ("duplicate-local", duplicate_allowed, fixture, target),
            ("missing-family", allowed, output / "missing-family.txt", target),
            ("empty-family", allowed, empty, target),
            ("malformed-family", allowed, malformed, target),
            ("wrong-mask", allowed, wrong_mask, target),
            ("repeated-block", allowed, repeated_block, target),
            ("duplicate-family", allowed, duplicated, target),
            ("bad-output", allowed, fixture, output / "absent-directory/out.txt"),
            ("output-alias", allowed, fixture, fixture),
        ]
        if Path("/dev/full").exists():
            cases.append(("special-output", allowed, fixture, Path("/dev/full")))
        before = sha(fixture)
        for label, local, families, witness in cases:
            result = run(name + "-" + label, command(executable, local, families, witness),
                         [executable, local, families])
            assert result.returncode != 0 and "VALIDATION=FAILED" in result.stderr, (name, label)
            assert "FINAL systems=" not in result.stdout, (name, label)
            negative_count += 1
        assert sha(fixture) == before

    # Exercise the output guard's positive-exit contract without pretending to
    # possess a geometric counterexample: this is an explicitly synthetic log.
    output_guard = output / "output-guard.cpp"
    output_guard.write_text(r'''#include "b81_input_checks.hpp"
#include <iostream>
int main(int argc, char** argv) {
    if (argc != 3) return 64;
    const std::string positive = "system=1 cand=1 nodes=1 full=1 lt=1 ln=1 result=P5+20T\nFINAL systems=1 survivors=1 nodes=1 full=1 line_tests=1 line_nodes=1\n";
    int rejected = 0;
    erdos506_audit::validate_output(positive, 2, 1, argv[1], 9, true, false);
    auto reject = [&](const std::string& text, int code, std::size_t count, const std::string& witness) {
        try { erdos506_audit::validate_output(text, code, count, witness, 9, true, false); }
        catch (const std::exception&) { ++rejected; return; }
        throw std::runtime_error("malformed output accepted");
    };
    reject(positive, 0, 1, argv[1]);
    reject(positive, 2, 2, argv[1]);
    reject("FINAL systems=1 survivors=1 nodes=1 full=1 line_tests=1 line_nodes=1\n", 2, 1, argv[1]);
    reject(positive, 2, 1, argv[2]);
    if (rejected != 4) return 1;
    std::cout << "OUTPUT_GUARD=PASSED synthetic_positive=1 rejected=4\n";
}
''')
    result = run("compile-output-guard", ["g++", "-O2", "-std=c++17", "-I", build,
                                         output_guard, "-o", output / "output-guard"],
                 [output_guard, build / "b81_input_checks.hpp"])
    assert result.returncode == 0
    result = run("output-guard-synthetic-cases", [output / "output-guard", output / "dynamic-valid.txt", empty])
    assert result.returncode == 0 and "synthetic_positive=1 rejected=4" in result.stdout
    stdout_failure_checked = False
    if Path("/dev/full").exists():
        command = [str(build / "dynamic"), "36", "35", "9", str(allowed),
                   str(output / "dynamic-valid.txt"), str(output / "stdout-full.witness")]
        with Path("/dev/full").open("w") as sink:
            result = subprocess.run(command, stdout=sink, stderr=subprocess.PIPE, text=True, timeout=60)
        error = output / "stdout-write-failure.stderr"
        error.write_text(result.stderr)
        assert result.returncode != 0 and "terminal stdout write failure" in result.stderr
        records.append({"name": "stdout-write-failure", "command": command,
                        "returncode": result.returncode, "stderr": str(error), "stderr_sha256": sha(error)})
        stdout_failure_checked = True

    # A modified original source must not be accepted as authenticated input.
    tampered = output / "tampered-source-tree"
    source_paths = [root / "lower/verify_B81_fixed_five_line21_dynamic.cpp",
                    k11 / "verify_B81_fixed_five_line21_128.cpp",
                    k12 / "verify_B81_fixed_five_line21.cpp", k13 / "verify_k13_corrected.cpp"]
    for source in source_paths:
        target = tampered / source.relative_to(root)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
    target = tampered / "lower/verify_B81_fixed_five_line21_dynamic.cpp"
    target.write_text(target.read_text() + "\n// deliberate source-authentication regression\n")
    builder = Path(__file__).resolve().with_name("build_fail_closed_b81.py")
    result = run("reject-modified-original-source", [sys.executable, builder, "--b81-root", tampered,
                                                   "--output", output / "rejected-source-build"])
    assert result.returncode != 0 and "Authenticated original source hash mismatch" in result.stderr

    # Reproduce the historical misleading zero-input success once, safely.
    result = run("legacy-missing-file", [work / "results/B81/terminal_dynamic", "36", "35", "9",
                                         allowed, output / "missing-family.txt", output / "legacy.witness"])
    assert result.returncode == 0 and "FINAL systems=0 survivors=0" in result.stdout

    runner = Path(__file__).resolve().with_name("run_lower_enumeration.py")
    engine = work / "results/B81/hfirst"
    tables = root / "lower"
    fresh_output = output / "lower-fresh"
    (fresh_output / "k9").mkdir(parents=True, exist_ok=True)
    for case in range(1, 62):
        (fresh_output / f"k9/case_{case:03d}.json").write_text('{"status":"DONE","systems":999999}\n')
        (fresh_output / f"k9/case_{case:03d}.systems").write_text("STALE INVALID DATA\n")
    command = [sys.executable, runner, "--fresh", "--engine", engine, "--tables", tables,
               "--output", fresh_output, "--workers", "1", "--k", "9"]
    result = run("lower-fresh-over-stale-json", command, [runner, engine, tables / "B81_k9_sym.tsv"])
    assert result.returncode == 0 and "B81_LOWER_FRESH=PASSED" in result.stdout
    summary = json.loads((fresh_output / "summary.json").read_text())
    assert summary["cached_json_read"] is False and summary["summaries"][0]["systems"] == 384
    records9 = [json.loads(path.read_text()) for path in sorted((fresh_output / "k9").glob("case_*.json"))]
    assert len(records9) == 61 and sum(row["status"] == "DONE" for row in records9) == 12
    assert sum(row["status"] == "EXCLUDED_PAIR_SLACK" for row in records9) == 49
    result = run("lower-requires-fresh", [x for x in command if x != "--fresh"])
    assert result.returncode != 0 and "--fresh is required" in result.stderr
    result = run("lower-zero-exit-no-output", [sys.executable, runner, "--fresh", "--engine", "/bin/true",
                 "--tables", tables, "--output", output / "lower-fake-engine", "--k", "9"])
    assert result.returncode != 0 and "B81_LOWER_FRESH=FAILED" in result.stdout
    report = {"status": "PASSED", "positive_engine_comparisons": positive_count,
              "negative_terminal_cases": negative_count, "legacy_zero_input_success_reproduced": True,
              "synthetic_positive_output_contract": "one accepted exit-2 case and four malformed-output rejections",
              "stdout_write_failure_checked": stdout_failure_checked,
              "modified_original_source_rejected": True,
              "fresh_lower_k9_cases": 61, "fresh_lower_k9_arithmetic_exclusions": 49,
              "fresh_lower_k9_engine_runs": 12, "fresh_lower_k9_systems": 384,
              "stale_json_reused": False, "commands": records}
    (output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print("B81_FAIL_CLOSED_AND_FRESH_RUNNER=PASSED")


if __name__ == "__main__":
    main()
