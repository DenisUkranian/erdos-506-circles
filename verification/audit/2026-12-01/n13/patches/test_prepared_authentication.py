#!/usr/bin/env python3
"""Test prepared-work authentication without executing any heavy search."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tools", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--workdir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    scripts, work, output = args.tools.resolve(), args.workdir.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    records = []

    def run(name, command, expected_success):
        result = subprocess.run(list(map(str, command)), text=True, capture_output=True, timeout=30)
        path = output / (name + ".log")
        path.write_text(result.stdout + result.stderr)
        if (result.returncode == 0) != expected_success:
            raise RuntimeError("Unexpected result: " + name + "\n" + path.read_text())
        record = {"name": name, "command": list(map(str, command)), "returncode": result.returncode,
                  "expected_success": expected_success, "log": str(path),
                  "log_sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        records.append(record)
        return result

    run("prepare", [sys.executable, scripts / "prepare_fresh_n13.py", "--archive", args.archive,
                    "--workdir", work], True)
    guard = [sys.executable, work / "scripts/verify_prepared_inputs.py", "--workdir", work]
    genuine = run("genuine-before", guard, True)
    count = json.loads(genuine.stdout.splitlines()[0])["immutable_files"]
    paths = [work / "fresh/B81/lower/verify_B81_fixed_five_line21_dynamic.cpp",
             work / "fresh/B81/lower/allowed214.tsv",
             next((work / "fresh/B81/nested").rglob("verify_k13_corrected.cpp")),
             work / "fresh/local63/n13_local_allowed_214.tsv"]
    for index, path in enumerate(paths):
        original = path.read_bytes()
        try:
            path.write_bytes(original + b"\nDELIBERATE_AUTHENTICATION_REGRESSION\n")
            result = run("tamper-" + str(index), guard, False)
            if "PREPARED_INPUT_AUTHENTICATION=FAILED" not in result.stderr:
                raise RuntimeError("Missing explicit authentication failure")
        finally:
            path.write_bytes(original)
    extra = work / "fresh/B81/lower/extra.cpp"
    try:
        extra.write_text("// unexpected extra source\n")
        run("added-source", guard, False)
    finally:
        extra.unlink(missing_ok=True)
    local = next((work / "local63").iterdir())
    run("lightweight-census", [sys.executable, work / "scripts/check_b81_b82_aggregate.py",
        work / "fresh/B81/lower/allowed214.tsv", "--excluded41", local / "n13_local_impossible_41.tsv",
        "--output", output / "census.json"], True)
    run("genuine-after-lightweight-stage", guard, True)
    original = paths[0].read_bytes()
    try:
        paths[0].write_bytes(original + b"\nDELIBERATE_AUTHENTICATION_REGRESSION\n")
        run("orchestrator-rejects-before-search", [sys.executable, work / "scripts/run_all_fresh.py"], False)
        if (work / "regenerate_B81_degrees.driver.log").exists():
            raise RuntimeError("Orchestrator reached search preparation after authentication failure")
    finally:
        paths[0].write_bytes(original)
    run("genuine-final-restored", guard, True)
    optimized = sorted((work / "scripts").glob("*.py")) + sorted(Path(__file__).resolve().parent.glob("*.py"))
    for index, path in enumerate(optimized):
        result = run("optimized-mode-" + str(index), [sys.executable, "-O", path], False)
        if "Optimized Python execution is unsupported" not in result.stderr:
            raise RuntimeError("Helper did not explicitly reject -O: " + str(path))
    result = {"status": "PASSED", "immutable_files": count, "source_table_nested_local_tampering_rejected": 4,
              "added_source_rejected": True, "genuine_before_and_after_accepted": True,
              "orchestrator_rejected_before_search": True, "optimized_helpers_rejected": len(optimized),
              "heavy_searches_repeated": False, "commands": records}
    (output / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print("PREPARED_AUTHENTICATION_REGRESSIONS=PASSED")


if __name__ == "__main__":
    main()
