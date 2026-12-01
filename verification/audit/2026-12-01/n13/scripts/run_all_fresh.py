#!/usr/bin/env python3
"""Rebuild and rerun all B80..83 and local-v63 engines in an empty work tree.

Maximum heavy concurrency is four processes: a three-worker B80/B81 lane and
a one-worker B82/B83/local lane. No archived result JSON is accepted as a run.
Historical B<=79 terminal engines are explicitly outside this replay.
"""
import concurrent.futures
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")

WORK = Path(__file__).resolve().parents[1]
RESULTS = WORK / "results"
if not (WORK / "prepared-inputs.json").is_file():
    raise SystemExit("Use prepare_fresh_n13.py first")
if RESULTS.exists() and any(RESULTS.iterdir()):
    raise SystemExit("Results already exist: prepare a new empty work directory for a fresh replay")
if (WORK / "fresh-run-started.json").exists():
    raise SystemExit("This work directory has already been used")
started = time.time()
(WORK / "fresh-run-started.json").write_text(json.dumps({"started_unix": started}) + "\n")
RESULTS.mkdir(exist_ok=True)


def run(name, extra=(), label=None):
    path = WORK / ((label or name) + ".driver.log")
    command = [sys.executable, str(WORK / "scripts" / (name + ".py")), *map(str,extra)]
    print("START " + name, flush=True)
    before = time.time()
    with path.open("w") as stream:
        process = subprocess.run(command, cwd=WORK, stdout=stream, stderr=subprocess.STDOUT)
    record = {"name": label or name, "command": command, "returncode": process.returncode,
              "elapsed_seconds": round(time.time() - before, 3), "log": str(path),
              "log_sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
    print("END " + name + " returncode=" + str(process.returncode), flush=True)
    if process.returncode:
        raise RuntimeError("Replay failed; inspect " + str(path))
    return record


def lane(names):
    return [run(name) for name in names]


local = next((WORK / "local63").iterdir())
records = [run("verify_prepared_inputs", label="verify_prepared_inputs-before"),
           run("check_b81_b82_aggregate", [WORK / "fresh/B81/lower/allowed214.tsv",
               "--excluded41", local / "n13_local_impossible_41.tsv", "--output", RESULTS / "aggregate-profile-census.json"]),
           run("regenerate_B81_degrees")]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    jobs = [
        pool.submit(lane, ["replay_B80", "replay_B81_and_B80_inherited", "check_inherited_linkage", "replay_B80_census"]),
        pool.submit(lane, ["replay_B82", "replay_local_and_B83"]),
    ]
    for job in jobs:
        records.extend(job.result())

records.append(run("verify_prepared_inputs", label="verify_prepared_inputs-after"))

summaries = {}
for name in ["B80", "B80-inherited", "B80-census", "B81", "B82", "local-and-B83"]:
    path = RESULTS / name / "summary.json"
    data = json.loads(path.read_text())
    if data["status"] != "PASSED":
        raise SystemExit("Failed terminal summary: " + name)
    summaries[name] = {"path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
result = {"status": "PASSED", "fresh": True, "cached_archive_results_used_as_proof": False,
          "historical_scope": "B80, B81, B82, B83, local v63 41-row classifier",
          "B_le_79_historical_engines": "NOT RERUN; separately superseded by the restored-centre mathematical proof",
          "commands": records, "summaries": summaries,
          "elapsed_seconds": round(time.time() - started, 3)}
(RESULTS / "all-fresh-summary.json").write_text(json.dumps(result, indent=2) + "\n")
print("N13_B80_TO_B83_AND_LOCAL_FRESH=PASSED", flush=True)
