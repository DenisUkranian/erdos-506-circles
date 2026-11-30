#!/usr/bin/env python3
"""Build and audit the complete in-repository Erdős 506 Lean proof.

The default mode uses already prepared dependencies.  --prepare explicitly
permits fetching the pinned dependencies and their Mathlib build cache.
No mode downloads the mathematical proof from another repository.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parent
UPSTREAM_COMMIT = "f647646e77e48c10cf7928d5203214b520537506"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.30.0"
LEAN_COMMIT = "d024af099ca4bf2c86f649261ebf59565dc8c622"
MATHLIB_COMMIT = "c5ea00351c28e24afc9f0f84379aa41082b1188f"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SUCCESS_MARKER = "ERDOS506_COMPLETE_FORMALIZATION=PASSED"
PUBLIC_THEOREMS = tuple("Erdos506.Complete." + name for name in (
    "selectedPoints_finite", "richSphere_radius_positive", "richSpheres_finite",
    "circles_eq_richSpheres", "circles_finite", "circleCount_eq_canonical",
    "cospherical_iff_contained_in_properCircle", "minimum_eq_v1Target",
    "exactMinimum_finset", "attainableCounts_eq_finset", "exactMinimum",
    "problem506", "universalLowerBound", "attainingConfiguration",
    "uniformMinimum", "smallMinimumValues", "exceptionEight", "minimumTwelve",
    "minimumThirteen", "minimumFourteen",
))
FIXED_INPUTS = {
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "LICENSE",
    "UPSTREAM_README.md", "PINNED_DEPENDENCIES.json", "UPSTREAM_FILES.json",
    "verify.py", "freeze_manifest.py",
}
SKIP_DIRS = {".lake", "runs", "__pycache__", ".git"}


class VerificationError(RuntimeError):
    """A reproducibility or proof-verification gate failed."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def checked_path(root: Path, relative: str) -> Path:
    part = PurePosixPath(relative)
    require(not part.is_absolute() and ".." not in part.parts and
            str(part) == relative, "Unsafe manifest path: " + relative)
    path = root / relative
    cursor = root
    for component in part.parts:
        cursor = cursor / component
        require(not cursor.is_symlink(), "Source symlink is not permitted: " + relative)
    require(path.is_file(), "Missing source input: " + relative)
    return path


def source_inputs(root: Path) -> list[str]:
    """List all project proof inputs; cached dependencies are audited separately."""
    found = set(FIXED_INPUTS)
    for base, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for dirname in dirs:
            require(not (Path(base) / dirname).is_symlink(),
                    "Unexpected source-directory symlink: " + str(Path(base) / dirname))
        for name in files:
            if name.endswith((".lean", ".lrat")):
                found.add((Path(base) / name).relative_to(root).as_posix())
    for relative in found:
        checked_path(root, relative)
    return sorted(found)


def verify_source_manifest(root: Path) -> dict:
    manifest = load_json(root / "SOURCE_MANIFEST.json")
    require(manifest.get("schema") == 1, "Unknown source-manifest schema")
    entries = manifest["files"]
    expected = {entry["path"]: entry for entry in entries}
    require(len(entries) == len(expected), "Duplicate source-manifest paths")
    actual = set(source_inputs(root))
    require(actual == set(expected),
            f"Source inventory differs: missing={sorted(set(expected) - actual)}, "
            f"unexpected={sorted(actual - set(expected))}")
    for relative, entry in expected.items():
        path = checked_path(root, relative)
        require(path.stat().st_size == entry["bytes"] and sha256(path) == entry["sha256"],
                "Source input changed: " + relative)
    return {"sha256": sha256(root / "SOURCE_MANIFEST.json"),
            "files": len(entries), "bytes": sum(entry["bytes"] for entry in entries)}


def verify_provenance(root: Path) -> dict:
    provenance = load_json(root / "UPSTREAM_FILES.json")
    require(provenance["commit"] == UPSTREAM_COMMIT, "Unexpected upstream proof commit")
    require(provenance["module_count"] == 419, "Canonical source closure must have 419 modules")
    seen = set()
    changes = 0
    for entry in provenance["files"]:
        relative = entry["path"]
        require(relative not in seen, "Duplicate provenance path: " + relative)
        seen.add(relative)
        content = checked_path(root, relative).read_bytes()
        if "import_change" in entry:
            change = entry["import_change"]
            # A recorded notice, if present, is outside the original source.
            notice = change.get("notice", "").encode()
            require(content.startswith(notice), "Import notice differs: " + relative)
            content = content[len(notice):]
            old_prefix = (change["old_imports"] + "\n\n").encode()
            new_prefix = (change["new_imports"] + "\n\n").encode()
            require(content.startswith(new_prefix), "Import patch differs: " + relative)
            body = content[len(new_prefix):]
            require(hashlib.sha256(body).hexdigest() == change["body_sha256"],
                    "Original proof body changed: " + relative)
            content = old_prefix + body
            changes += 1
        require(hashlib.sha256(content).hexdigest() == entry["upstream_sha256"],
                "Vendored source differs from recorded upstream bytes: " + relative)
    require(changes == 8, "Exactly eight recorded import-only changes are expected")
    modules = {p[:-5].replace("/", ".") for p in seen if p.endswith(".lean")}
    require(len(modules) == 419, "Upstream module inventory differs")
    return {"commit": UPSTREAM_COMMIT, "modules": len(modules),
            "import_only_changes": changes, "files": len(seen),
            "all_original_proof_bodies_unchanged": True}


def code_only(source: str) -> str:
    """Blank Lean comments and strings, retaining line numbers for diagnostics."""
    result = list(source)
    depth, quoted, i = 0, False, 0
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
            elif pair == "-/":
                depth -= 1
            else:
                if source[i] != "\n":
                    result[i] = " "
                i += 1
                continue
            result[i:i + 2] = [" ", " "]
            i += 2
        elif quoted:
            if source[i] == "\\" and i + 1 < len(source):
                result[i] = " "
                if source[i + 1] != "\n":
                    result[i + 1] = " "
                i += 2
            else:
                if source[i] == '"':
                    quoted = False
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif pair == "/-":
            depth = 1
            result[i:i + 2] = [" ", " "]
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            if end < 0:
                end = len(source)
            result[i:end] = [" "] * (end - i)
            i = end
        elif source[i] == '"':
            result[i] = " "
            quoted = True
            i += 1
        else:
            i += 1
    require(depth == 0 and not quoted, "Unclosed Lean comment or string")
    return "".join(result)


def imports(code: str) -> list[str]:
    names = []
    for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", code):
        for name in match[1].split():
            require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name)
                    is not None, "Unsupported import syntax: " + name)
            names.append(name)
    return names


def verify_source_closure(root: Path) -> dict:
    lean_paths = [p for p in source_inputs(root) if p.endswith(".lean")]
    codes = {p: code_only((root / p).read_text(encoding="utf-8")) for p in lean_paths}
    forbidden = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe)\b|debug\.skipKernelTC")
    for path, code in codes.items():
        match = forbidden.search(code)
        require(match is None, "Forbidden project-source token in " + path +
                (": " + match[0] if match else ""))
    pending, reached, external = ["Erdos506"], set(), set()
    while pending:
        module = pending.pop()
        if module in reached:
            continue
        path = module.replace(".", "/") + ".lean"
        require(path in codes, "Missing local proof module: " + module)
        reached.add(module)
        for imported in imports(codes[path]):
            if imported == "Erdos506" or imported.startswith("Erdos506."):
                pending.append(imported)
            else:
                external.add(imported)
    expected = {module.replace(".", "/") + ".lean" for module in reached}
    require(set(lean_paths) == expected | {"CompleteAxioms.lean"},
            "Project contains Lean sources outside the public dependency closure")
    require(imports(codes["CompleteAxioms.lean"]) == ["Erdos506.CompleteSolution"],
            "Axiom-audit imports differ from the public endpoint")
    require(len(reached) == 421, "Expected 419 upstream modules plus endpoint and root")
    provenance = load_json(root / "UPSTREAM_FILES.json")
    upstream = {p["path"][:-5].replace("/", ".") for p in provenance["files"]
                if p["path"].endswith(".lean")}
    require(upstream == reached - {"Erdos506", "Erdos506.CompleteSolution"},
            "Canonical source provenance does not match the public import closure")
    return {"public_root": "Erdos506", "project_modules": len(reached),
            "upstream_modules": len(upstream), "audit_modules": 1,
            "external_direct_imports": sorted(external),
            "forbidden_source_tokens": []}


def verify_pin_files(root: Path) -> dict:
    pins = load_json(root / "PINNED_DEPENDENCIES.json")
    require(pins["lean_toolchain"] == LEAN_TOOLCHAIN and pins["lean_commit"] == LEAN_COMMIT,
            "Unexpected recorded Lean pin")
    require((root / "lean-toolchain").read_text().strip() == LEAN_TOOLCHAIN,
            "Lean toolchain differs from the pinned version")
    config = tomllib.loads((root / "lakefile.toml").read_text())
    require(config.get("defaultTargets") == ["Erdos506"], "Public build target differs")
    require(config.get("require") == [{"name": "mathlib", "scope": "leanprover-community",
                                       "rev": MATHLIB_COMMIT}], "Lake direct dependency differs")
    require(not (root / "lakefile.lean").exists(), "Unexpected overriding lakefile.lean")
    manifest = load_json(root / "lake-manifest.json")
    require(manifest["packagesDir"] == ".lake/packages", "Dependency directory changed")
    expected = {p["name"]: p for p in pins["packages"]}
    actual = {p["name"]: p for p in manifest["packages"]}
    require(len(actual) == len(manifest["packages"]) == len(expected) == 9,
            "Duplicate or missing pinned dependencies")
    require(set(actual) == set(expected), "Dependency inventory changed")
    for name, dep in actual.items():
        require(dep["type"] == "git" and dep.get("subDir") is None and
                dep["url"] == expected[name]["url"] and dep["rev"] == expected[name]["rev"],
                "Dependency pin changed: " + name)
    require(actual["mathlib"]["rev"] == MATHLIB_COMMIT and
            actual["mathlib"]["inputRev"] == MATHLIB_COMMIT, "Mathlib revision differs")
    return pins


def verify_dependency_checkouts(root: Path, pins: dict) -> dict:
    verified = {}
    for dependency in pins["packages"]:
        name = dependency["name"]
        directory = root / ".lake/packages" / name
        require(directory.is_dir(), "Dependency is not prepared: " + name +
                "; run verify.py --prepare once with network access")
        result = subprocess.run(["git", "rev-parse", "HEAD"], cwd=directory,
                                capture_output=True, text=True)
        require(result.returncode == 0 and result.stdout.strip() == dependency["rev"],
                "Dependency checkout is at the wrong commit: " + name)
        clean = subprocess.run(["git", "diff", "HEAD", "--exit-code", "--quiet", "--no-ext-diff"],
                               cwd=directory, capture_output=True)
        require(clean.returncode == 0, "Dependency has tracked modifications: " + name)
        # Untracked Lean sources could shadow imported modules; build outputs are ignored.
        extra = subprocess.run(["git", "ls-files", "--others", "--exclude-standard", "-z"],
                               cwd=directory, capture_output=True, text=True)
        require(extra.returncode == 0, "Cannot inspect dependency source inventory: " + name)
        require(not any(path.endswith(".lean") for path in extra.stdout.split("\0")),
                "Dependency has untracked Lean sources: " + name)
        verified[name] = result.stdout.strip()
    return verified


def audit_axioms(output: str) -> dict[str, list[str]]:
    reports = {}
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))")
    for match in pattern.finditer(output):
        name, entries, _ = match.groups()
        require(name not in reports, "Duplicate axiom report: " + name)
        axioms = {item.strip() for item in (entries or "").split(",") if item.strip()}
        require(not (axioms - STANDARD_AXIOMS),
                "Nonstandard transitive axioms in " + name + ": " + str(sorted(axioms)))
        reports[name] = sorted(axioms)
    require(set(reports) == set(PUBLIC_THEOREMS),
            f"Axiom reports differ: missing={sorted(set(PUBLIC_THEOREMS) - reports.keys())}, "
            f"unexpected={sorted(reports.keys() - set(PUBLIC_THEOREMS))}")
    return reports


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true",
                        help="Fetch pinned dependencies and Mathlib cache before verification")
    parser.add_argument("--fresh", action="store_true",
                        help="Additionally recheck the public environment with leanchecker --fresh")
    parser.add_argument("--jobs", type=int, default=2, help="Lean worker threads (default: 2)")
    parser.add_argument("--log-dir", type=Path, help="New directory for this run's logs and JSON result")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    started = dt.datetime.now(dt.timezone.utc)
    stamp = started.strftime("%Y%m%dT%H%M%SZ") + "-" + str(os.getpid())
    logs = (args.log_dir or ROOT / "runs" / stamp).resolve()
    logs.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    record = {"schema": 1, "status": "running", "started_utc": started.isoformat(),
              "project": str(ROOT), "jobs": args.jobs, "prepare_requested": args.prepare,
              "fresh_requested": args.fresh, "stages": []}

    def save() -> None:
        temporary = logs / "validation.json.tmp"
        temporary.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n")
        temporary.replace(logs / "validation.json")

    def run(name: str, command: list[str]) -> str:
        print(name, flush=True)
        begin = time.monotonic()
        log = logs / (name + ".log")
        with log.open("w", encoding="utf-8") as output:
            result = subprocess.run(command, cwd=ROOT, env=env,
                                    stdout=output, stderr=subprocess.STDOUT)
        record["stages"].append({"name": name, "command": command,
                                  "exit_code": result.returncode,
                                  "seconds": round(time.monotonic() - begin, 3),
                                  "log": log.name, "log_sha256": sha256(log)})
        save()
        require(result.returncode == 0, f"{name} exited {result.returncode}; inspect {log}")
        return log.read_text(encoding="utf-8", errors="replace")

    save()
    try:
        record["source_manifest"] = verify_source_manifest(ROOT)
        record["provenance"] = verify_provenance(ROOT)
        record["source_closure"] = verify_source_closure(ROOT)
        pins = verify_pin_files(ROOT)
        save()
        if args.prepare:
            cache_roots = [name for name in record["source_closure"]["external_direct_imports"]
                           if name.startswith(("Mathlib.", "Batteries."))]
            run("prepare-pinned-cache", ["lake", "exe", "cache", "get", *cache_roots])
            verify_source_manifest(ROOT)
            verify_pin_files(ROOT)
        record["dependency_commits"] = verify_dependency_checkouts(ROOT, pins)
        version = run("lean-version", ["lake", "--no-cache", "env", "lean", "--version"])
        require("version 4.30.0," in version and "commit " + LEAN_COMMIT in version,
                "Wrong Lean compiler; use the exact pinned Lean 4.30.0 toolchain")
        record["lean_version"] = version.strip()
        run("build-public-proof", ["lake", "--no-cache", "--rehash", "build", "Erdos506"])
        output = run("public-axioms", ["lake", "--no-cache", "env", "lean",
                                       "-DwarningAsError=true", "CompleteAxioms.lean"])
        record["axioms"] = audit_axioms(output)
        record["public_theorems_checked"] = len(record["axioms"])
        if args.fresh:
            run("fresh-kernel-replay", ["lake", "--no-cache", "env", "leanchecker",
                                         "--fresh", "Erdos506"])
            record["fresh_kernel_replay"] = "passed"
        else:
            record["fresh_kernel_replay"] = "not_requested"
        require(verify_source_manifest(ROOT) == record["source_manifest"],
                "Source manifest changed during verification")
        verify_pin_files(ROOT)
        require(verify_dependency_checkouts(ROOT, pins) == record["dependency_commits"],
                "Dependency checkouts changed during verification")
        record["status"] = "passed"
        record["success_marker"] = SUCCESS_MARKER
        record["completed_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        save()
        print("Evidence: " + str(logs), flush=True)
        print(SUCCESS_MARKER, flush=True)
        return 0
    except (VerificationError, OSError, ValueError, KeyError, TypeError, KeyboardInterrupt) as exc:
        record["status"] = "interrupted" if isinstance(exc, KeyboardInterrupt) else "failed"
        record["error"] = str(exc) or type(exc).__name__
        record["completed_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        save()
        print("VERIFICATION FAILED: " + record["error"], file=sys.stderr, flush=True)
        print("Evidence: " + str(logs), file=sys.stderr, flush=True)
        return 130 if isinstance(exc, KeyboardInterrupt) else 1


if __name__ == "__main__":
    sys.exit(main())
