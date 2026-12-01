#!/usr/bin/env python3
"""Record every inherited B80 terminal's actual stdout and exact input coverage."""
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")
WORK = Path(__file__).resolve().parents[1]
SOURCE = WORK / "fresh/B80/inherited_v57"
OUTPUT = WORK / "results/B80-inherited"
OUTPUT.mkdir(parents=True, exist_ok=True)
records = []


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(name, command, inputs):
    log = OUTPUT / (name + ".log")
    before = time.time()
    with log.open("w") as stream:
        result = subprocess.run(list(map(str, command)), cwd=OUTPUT, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=14400)
    record = {"name": name, "command": list(map(str, command)), "returncode": result.returncode,
              "seconds": round(time.time()-before, 3), "log": str(log), "log_sha256": sha(log),
              "inputs": [{"path": str(path), "sha256": sha(path)} for path in inputs]}
    records.append(record)
    (OUTPUT / "progress.json").write_text(json.dumps(records, indent=2) + "\n")
    print(json.dumps(record), flush=True)
    if result.returncode:
        raise SystemExit("Inherited B80 step failed: " + name)
    return log.read_text()


out = run("input-linkage", ["python3", WORK / "scripts/check_inherited_linkage.py"],
          [SOURCE / "n13_B80_two6_grouped_farkas.json", SOURCE / "n13_B80_two6_exact_cases.tsv"])
assert "B80_INHERITED_INPUT_LINKAGE=PASSED rows=135" in out
source = SOURCE / "verify_n13_B80_4620122_Cuntz_terminal.cpp"
run("compile-k12", ["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pedantic",
                    source, "-o", OUTPUT / "k12"], [source])
out = run("k12", [OUTPUT / "k12"], [source])
assert "cases=161 total_nodes=121195 total_leaves=0" in out
assert "profile (46,20,12,2): Cuntz terminal PASSED" in out
script = SOURCE / "verify_n13_B80_two6_grouped_farkas.py"
cert = SOURCE / "n13_B80_two6_grouped_farkas.json"
out = run("rational-farkas", ["python3", script, cert], [script, cert])
assert re.search(r"^degree_orbits=54466 certificates=\d+ exact_residuals=135$", out, re.M)
assert "all exact rational grouped Farkas certificates verified" in out
source = SOURCE / "verify_n13_B80_two6_exact.cpp"
run("compile-exact", ["g++", "-O3", "-std=c++17", source, "-o", OUTPUT / "exact"], [source])
table = SOURCE / "n13_B80_two6_exact_cases.tsv"
out = run("exact-135", [OUTPUT / "exact", table], [source, table])
cases = re.findall(r"^case=(\d+) k=(\d+) intersection=(\d+) nodes=(\d+) five_solutions=(\d+) four_tests=(\d+) four_nodes=(\d+) impossible$",
                   out, re.M)
assert [int(row[0]) for row in cases] == list(range(1, 136))
summary = re.findall(r"^exact_cases=(\d+) total_nodes=(\d+) full_survivors=(\d+)$", out, re.M)
assert len(summary) == 1 and int(summary[0][0]) == 135 and int(summary[0][2]) == 0
assert sum(int(row[3]) for row in cases) == int(summary[0][1])
assert "B=80 two-6 exact residual search: PASSED" in out
result = {"status": "PASSED", "fresh": True, "k12_cases": 161, "rational_degree_orbits": 54466,
          "exact_residual_cases": 135, "exact_nodes": int(summary[0][1]), "full_survivors": 0,
          "runs": records}
(OUTPUT / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
print("B80_INHERITED_FULL_STDOUT_REPLAY=PASSED", flush=True)
