#!/usr/bin/env python3
"""Prepare an empty, portable work tree from authenticated n13 ZIP packages.

Only packages/n13/B80..B83.zip are read from the outer release archive.
The imported full Lean development is neither extracted nor needed.
"""
import argparse
import hashlib
import json
import importlib.util
import shutil
import zipfile
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")

EXPECTED = {
    "B80": "9d4ea178221464adef2a20cd16954df910ed96dab21cabdf07d2ae98da68f904",
    "B81": "f9d6891fff833e7b6635cfdb216f16c9bda4a6fa1b898f8a2617cd8ccddb3fa2",
    "B82": "30c0462d32fdde3203099dea68ff27e4de9ec10f836675e6c485c60ece60364c",
    "B83": "dacc2e5f488dd7d66464af9d7710e7405be71c47e5202b0b25c3a1295bd87f84",
}
SCRIPTS = [
    "prepare_fresh_n13.py", "run_all_fresh.py", "replay_B80.py", "replay_B82.py",
    "regenerate_B81_degrees.py", "replay_B81_and_B80_inherited.py",
    "replay_local_and_B83.py", "check_inherited_linkage.py",
    "replay_B80_inherited.py",
    "replay_B80_census.py",
    "check_b81_b82_aggregate.py",
    "verify_prepared_inputs.py",
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract(path, target):
    target.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(path) as archive:
        for member in archive.infolist():
            candidate = (target / member.filename).resolve()
            if not candidate.is_relative_to(target.resolve()):
                raise ValueError("ZIP member escapes its extraction directory")
            if ((member.external_attr >> 16) & 0o170000) == 0o120000:
                raise ValueError("ZIP symbolic links are unsupported")
        archive.extractall(target)
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--workdir", type=Path, required=True)
    args = parser.parse_args()
    work = args.workdir.resolve()
    if work.exists() and any(work.iterdir()):
        parser.error("--workdir must be absent or empty; no retained run can be reused")
    work.mkdir(parents=True, exist_ok=True)
    records = []
    with zipfile.ZipFile(args.archive) as archive:
        for name, expected in EXPECTED.items():
            matches = [member for member in archive.namelist()
                       if member.endswith("/packages/n13/" + name + ".zip")]
            if len(matches) != 1:
                raise ValueError(f"Expected one release member for {name}")
            path = work / (name + ".zip")
            path.write_bytes(archive.read(matches[0]))
            if sha(path) != expected:
                raise ValueError(f"Authenticated package hash mismatch: {name}")
            original = extract(path, work / name)
            roots = list(original.iterdir())
            if len(roots) != 1 or not roots[0].is_dir():
                raise ValueError(f"Unexpected package root: {name}")
            fresh = work / "fresh" / name
            shutil.copytree(roots[0], fresh)
            files = []
            for source in sorted(roots[0].rglob("*")):
                if source.is_file() and source.suffix in {".cpp", ".py", ".sh", ".tsv"}:
                    copied = fresh / source.relative_to(roots[0])
                    if sha(source) != sha(copied):
                        raise ValueError(f"Working-copy mismatch: {copied}")
                    files.append({"relative_path": str(source.relative_to(roots[0])), "sha256": sha(source)})
            records.append({"package": name, "member": matches[0], "sha256": expected, "sources": files})
    b81 = work / "fresh/B81"
    for path in sorted(b81.glob("*.zip")):
        extract(path, b81 / "nested" / path.stem)
    local = b81 / "Erdos506_N13_LOCAL_41_COMPLETE_2026-08-20_v63.zip"
    if sha(local) != "979b1289fb9cc6c7fc01d04f2ee89a54fd240b04126a87bb8be0a1ab29d598ad":
        raise ValueError("Local-classifier archive hash mismatch")
    extract(local, work / "local63")
    local_root = next((work / "local63").iterdir())
    shutil.copytree(local_root, work / "fresh/local63")
    original_b83_runner = (work / "fresh/B83/run_B83_complete_audit.sh").read_text()
    if original_b83_runner.count("--workers 5") != 4:
        raise ValueError("Unexpected B83 worker configuration")
    (work / "fresh/B83/run_reaudit_serial.sh").write_text(original_b83_runner.replace("--workers 5", "--workers 1"))
    script_root = Path(__file__).resolve().parent
    (work / "scripts").mkdir()
    for name in SCRIPTS:
        shutil.copyfile(script_root / name, work / "scripts" / name)
    identity = {"archive": str(args.archive.resolve()), "archive_sha256": sha(args.archive),
                "packages": records, "retained_results_reused": False}
    module_spec = importlib.util.spec_from_file_location("prepared_guard", script_root / "verify_prepared_inputs.py")
    guard = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(guard)
    identity["immutable_files"] = guard.inventory(work)
    identity["mutable_exclusions"] = sorted(guard.MUTABLE_LOCAL) + ["fresh/B83/.audit_build/**", "**/__pycache__/**"]
    (work / "prepared-inputs.json").write_text(json.dumps(identity, indent=2) + "\n")
    (work / "prepared-inputs.sha256").write_text(sha(work / "prepared-inputs.json") + "\n")
    guard.verify(work)
    print("N13_FRESH_WORKDIR=PREPARED " + str(work))
    print("Run: python3 " + str(work / "scripts/run_all_fresh.py"))


if __name__ == "__main__":
    main()
