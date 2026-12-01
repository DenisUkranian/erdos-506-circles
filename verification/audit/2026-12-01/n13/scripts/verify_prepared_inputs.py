#!/usr/bin/env python3
"""Authenticate prepared immutable sources and inputs before or after replay."""
import argparse
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Optimized Python execution is unsupported")

EXPECTED_PACKAGES = {
    "B80": "9d4ea178221464adef2a20cd16954df910ed96dab21cabdf07d2ae98da68f904",
    "B81": "f9d6891fff833e7b6635cfdb216f16c9bda4a6fa1b898f8a2617cd8ccddb3fa2",
    "B82": "30c0462d32fdde3203099dea68ff27e4de9ec10f836675e6c485c60ece60364c",
    "B83": "dacc2e5f488dd7d66464af9d7710e7405be71c47e5202b0b25c3a1295bd87f84",
}
MUTABLE_LOCAL = {
    "fresh/local63/root_allowable",
    "fresh/local63/root_classification_progress.json",
    "fresh/local63/root_classification_progress.partial.json",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(work):
    answer = []
    for folder in ("fresh", "local63", "scripts"):
        root = work / folder
        if not root.is_dir():
            raise ValueError("missing protected directory: " + folder)
        for path in sorted(root.rglob("*")):
            relative = path.relative_to(work).as_posix()
            if "__pycache__" in path.parts or relative.startswith("fresh/B83/.audit_build/"):
                continue
            if relative in MUTABLE_LOCAL:
                continue
            if path.is_symlink():
                raise ValueError("unexpected symbolic link: " + relative)
            if path.is_file():
                answer.append({"path": relative, "bytes": path.stat().st_size, "sha256": sha(path)})
    return sorted(answer, key=lambda row: row["path"])


def verify(work):
    path = work / "prepared-inputs.json"
    expected_manifest_hash = (work / "prepared-inputs.sha256").read_text().strip()
    if sha(path) != expected_manifest_hash:
        raise ValueError("prepared input manifest was modified")
    data = json.loads(path.read_text())
    for name, expected in EXPECTED_PACKAGES.items():
        if sha(work / (name + ".zip")) != expected:
            raise ValueError("authenticated package changed: " + name)
    expected = {row["path"]: row for row in data["immutable_files"]}
    actual = {row["path"]: row for row in inventory(work)}
    missing = sorted(expected.keys() - actual.keys())
    added = sorted(actual.keys() - expected.keys())
    changed = sorted(name for name in expected.keys() & actual.keys() if expected[name] != actual[name])
    if missing or added or changed:
        raise ValueError("immutable input/source mismatch: " + json.dumps({"missing": missing, "added": added, "changed": changed}))
    return {"status": "PASSED", "immutable_files": len(expected), "manifest_sha256": expected_manifest_hash,
            "authenticated_packages": sorted(EXPECTED_PACKAGES)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workdir", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try:
        result = verify(args.workdir.resolve())
    except (OSError, ValueError, KeyError) as error:
        raise SystemExit("PREPARED_INPUT_AUTHENTICATION=FAILED " + str(error))
    print(json.dumps(result, sort_keys=True))
    print("PREPARED_INPUT_AUTHENTICATION=PASSED")


if __name__ == "__main__":
    main()
