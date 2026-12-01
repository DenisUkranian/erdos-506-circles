#!/usr/bin/env python3
"""Run independent finite arithmetic checks, with an optional Lean kernel check."""

from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
SCRIPTS = (
    "verify_n11_B54_residues.py",
    "verify_n13_restored_centre.py",
    "verify_n14_restored_centre.py",
    "verify_n15_restored_centre.py",
)
THEOREMS = {
    "thirteen_profiles", "four_six_block_degrees", "thirteen_contradiction",
    "fourteen_contradiction", "fifteen_contradiction",
    "eleven_four_five_blocks", "eleven_five_five_blocks",
    "eleven_six_five_blocks", "eleven_six_equality",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def execute(command, destination):
    started = time.monotonic()
    run = subprocess.run(command, cwd=HERE, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, check=False)
    destination.write_text(run.stdout)
    record = {
        "command": [str(x) for x in command], "returncode": run.returncode,
        "seconds": round(time.monotonic() - started, 3),
        "log": destination.name,
        "log_sha256": sha256(destination.read_bytes()).hexdigest(),
    }
    return run, record


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="Lean 4.30.0 executable")
    parser.add_argument("--n11-seven", action="store_true",
                        help="also compile and replay 50 general rooted jobs for the n11 k=7 profile")
    parser.add_argument("--output", type=Path, required=True,
                        help="new directory for fresh logs; must not already exist")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    sources = (*SCRIPTS, "verify_n11_B54_seven_five_blocks.py",
               "RestoredCentreArithmetic.lean", "run_checks.py")
    report = {
        "status": "RUNNING", "started_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Independent arithmetic checks; geometric hypotheses remain explicit",
        "source_sha256": {name: sha256((HERE/name).read_bytes()).hexdigest()
                          for name in sources},
        "python_version": sys.version, "runs": [], "lean_requested": bool(args.lean),
    }
    try:
        for name in SCRIPTS:
            run, record = execute([sys.executable, str(HERE/name)], output/(name+".log"))
            report["runs"].append(record)
            require(run.returncode == 0, f"{name}: nonzero exit")
            parsed = json.loads(run.stdout)
            require(parsed.get("status") == "PASS", f"{name}: missing PASS status")
            record["result"] = parsed
        if args.n11_seven:
            name = "verify_n11_B54_seven_five_blocks.py"
            run, record = execute([sys.executable, str(HERE/name), "--source",
                                   str(HERE.parent/"n12/local/root_allowable.cpp")],
                                  output/(name+".log"))
            report["runs"].append(record)
            require(run.returncode == 0, "n11 seven-five-block rooted replay failed")
            parsed = json.loads(run.stdout)
            require(parsed.get("status") == "PASS", "n11 rooted replay missing PASS")
            record["result"] = parsed
        if args.lean:
            lean = str(args.lean.resolve())
            version, record = execute([lean, "--version"], output/"lean-version.log")
            report["runs"].append(record)
            require(version.returncode == 0 and
                    re.search(r"Lean \(version 4\.30\.0(?:,|\s)", version.stdout),
                    "Expected Lean 4.30.0")
            run, record = execute([lean, "-DwarningAsError=true",
                                   "RestoredCentreArithmetic.lean"],
                                  output/"lean-arithmetic.log")
            report["runs"].append(record)
            require(run.returncode == 0, "Lean arithmetic compilation failed")
            matches = re.findall(
                r"'IndependentCircleArithmetic\.(\w+)' depends on axioms: \[([^\]]*)\]",
                run.stdout)
            require(len(matches) == len(THEOREMS) and
                    {name for name, _ in matches} == THEOREMS,
                    "Incomplete or duplicate theorem axiom reports")
            axioms = {}
            for name, words in matches:
                used = {word.strip() for word in words.split(",") if word.strip()}
                require(used <= ALLOWED_AXIOMS, f"{name}: unexpected axioms {used}")
                axioms[name] = sorted(used)
            report["lean_axioms"] = axioms
        report["status"] = "PASSED"
    except Exception as error:
        report.update(status="FAILED", error=str(error))
        raise
    finally:
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (output/"summary.json").write_text(json.dumps(report, indent=2)+"\n")
    print("ERDOS506_INDEPENDENT_ARITHMETIC=PASSED")
    print("Lean arithmetic: " + ("PASSED" if args.lean else "not requested"))
    print("Scope: explicit arithmetic consequences, not a full geometry formalization.")


if __name__ == "__main__":
    main()
