#!/usr/bin/env python3
"""Fresh inherited local census and the five-six-block arithmetic exclusion.

The census also prints B79 candidates; it does not close B79 terminals.
"""
import hashlib
import json
import subprocess
import time
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")
WORK = Path(__file__).resolve().parents[1]
SOURCE = WORK / "fresh/B80/inherited_v57"
OUTPUT = WORK / "results/B80-census"
OUTPUT.mkdir(parents=True, exist_ok=True)
records = []


def run(name, command, source):
    path = OUTPUT / (name + ".log")
    before = time.time()
    with path.open("w") as stream:
        result = subprocess.run(list(map(str, command)), stdout=stream, stderr=subprocess.STDOUT, timeout=3600)
    record = {"name": name, "command": list(map(str, command)), "returncode": result.returncode,
              "seconds": round(time.time()-before, 3), "log": str(path),
              "log_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
              "source": str(source), "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    records.append(record)
    if result.returncode:
        raise SystemExit("Census step failed: " + name)
    return path.read_text()


source = SOURCE / "verify_n13_B80_local_frontier.cpp"
run("compile-local-census", ["g++", "-O3", "-std=c++17", source, "-o", OUTPUT / "local-census"], source)
out = run("local-census", [OUTPUT / "local-census"], source)
assert "B=80 exact-local rows=14 certified terminals=4 unresolved frontier rows=10" in out
source = SOURCE / "verify_n13_five_six_blocks_impossible.py"
out = run("five-six-blocks", ["python3", source], source)
assert "minimum point-pair count=21" in out
assert "maximum allowed by pairwise block intersections=20" in out
assert "five six-point generalized-circle blocks on 13 points: IMPOSSIBLE" in out
result = {"status": "PASSED", "fresh": True, "B80_local_profiles": 14,
          "B79_scope": "profile census only, not historical terminal closure",
          "five_six_blocks_impossible": True, "runs": records}
(OUTPUT / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
print("B80_CENSUS_AND_FIVE_SIX_BLOCKS=PASSED", flush=True)
