#!/usr/bin/env python3
"""Fresh finite replay of the authenticated Erdos 506 v1.0.3 package.

Scope: n8, n9, n10 non-SAT core, three n11 phases and M3 census/linkage,
full n15 regeneration, independent D0 census, strict h6/h7 checks and
negative controls, n16, and the uniform tail.

This driver does not repeat n12, n13, Lean, or the separate 122-case n10
SAT certificate run. It never replaces an archived source file.

Both --work and --output must be new directories. Generated binaries and
the /dev/full control remain in --work. Only logs, receipts, source hashes,
test-only source copies, and small input/census fixtures enter --output.
"""
from __future__ import annotations

import argparse
import datetime as dt
import difflib
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import time
import traceback
import urllib.request
import zipfile


RELEASE_URL = (
    "https://github.com/DenisUkranian/erdos-506-circles/"
    "releases/download/v1.0.3/Erdos506.zip"
)
OUTER_SHA256 = (
    "851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd"
)
OUTER_BYTES = 14134351
BASE_SHA256 = (
    "701659ae999fb6404d8624fb8a9d38a84d8faba6ccb583d24119357c28675d6a"
)
BASE_NAME = "Erdos506_MASTER_BY_N_2026-08-20_v57_RECOVERY_CHECKPOINT"

REPLAY = "verification/independent/replay/"
OVERRIDES = "verification/independent/overrides/n15/"
PUBLIC_PINS = {
    REPLAY + "regenerate_n11_m3_supports.py":
        "0eb6df922ab0005046684587198fade96184329512137b54eef9c932b945a5b0",
    REPLAY + "run_n15_d0_census.py":
        "b354554a357fb4f766a37aba1ebfab6ed4c3220a28cc169e263982b69465956e",
    REPLAY + "regenerate_n15_d0_fives.cpp":
        "657ada987c549e0d8814fd1c49aad1435ea6797326d60d9a45073d2d1fa37e74",
    OVERRIDES + "check_h6_D123_five_residue.cpp":
        "6d3b70e7448a6b8cec608c0f8cc98fdac0d7ad1381bcbd30d8fb90fcb559849c",
    OVERRIDES + "check_h7_D03_five_residue.cpp":
        "69b427751954c0ca8f1180e07b2b2c5143c828ec3934de5a7639732b736c07ec",
}
D0_SUPPORT_SOURCE_SHA256 = (
    "5d08f3dbcdff97885e73b317edbf1f0bc66e134c0532b85d07d0aee805b9d10e"
)
CODE_SUFFIXES = {
    ".py", ".pyi", ".cpp", ".cc", ".c", ".h", ".hpp",
    ".sh", ".js", ".mjs", ".lean", ".wasm",
}
BAD_INPUTS = (
    "missing", "truncated", "wrong_count", "bad_mask",
    "duplicate", "bad_terminator", "bad_shape",
)
BAD_MESSAGES = {
    "missing": "cannot open support file",
    "truncated": "truncated support record",
    "wrong_count": "wrong support record count",
    "bad_mask": "out-of-range support mask",
    "duplicate": "duplicate support record",
    "bad_terminator": "bad support record terminator",
    "bad_shape": "support circle does not have six points",
}
STRICT = {
    6: {
        "source": OVERRIDES + "check_h6_D123_five_residue.cpp",
        "marker": "n=15 h6 D1-D3 strict residue verification: PASSED",
        "counts": {
            "D1p0": 1, "D1p1": 18, "D1p2": 17,
            "D2p0": 19, "D2p1": 74, "D3p0": 73,
        },
        "first": "h6_D1_profile0_orbits.bin",
        "nonempty": "h6_D1_profile0_orbits.bin",
        "duplicate": "h6_D1_profile1_orbits.bin",
    },
    7: {
        "source": OVERRIDES + "check_h7_D03_five_residue.cpp",
        "marker": "n=15 h7 D0-D3 strict residue verification: PASSED",
        "counts": {
            "D0p0": 0, "D0p1": 6, "D0p2": 5, "D0p3": 0, "D0p4": 4,
            "D1p0": 22, "D1p1": 6, "D2p0": 76, "D2p1": 8, "D3p0": 63,
        },
        "first": "h7_D0_profile0_orbits.bin",
        "nonempty": "h7_D0_profile1_orbits.bin",
        "duplicate": "h7_D0_profile1_orbits.bin",
    },
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n",
                         encoding="utf-8")
    temporary.replace(path)


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def validate_zip(path):
    """Validate names, CRCs, and absence of symlinks before external unzip."""
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        names = [item.filename for item in infos]
        require(len(names) == len(set(names)), "Duplicate ZIP member name")
        require(sum(item.file_size for item in infos) <= 2 * 1024**3,
                "Unexpected ZIP expansion size")
        for item in infos:
            name = item.filename
            member = PurePosixPath(name)
            require(name and "\\" not in name and not member.is_absolute()
                    and ".." not in member.parts,
                    "Unsafe ZIP member: " + repr(name))
            mode = (item.external_attr >> 16) & 0xFFFF
            require(not stat.S_ISLNK(mode),
                    "Symlink ZIP member: " + repr(name))
        require(archive.testzip() is None, "ZIP CRC failure")
        return {"members": len(infos),
                "uncompressed_bytes": sum(item.file_size for item in infos)}


def code_file(path):
    return path.suffix in CODE_SUFFIXES or path.name in {
        "Makefile", "CMakeLists.txt",
    }


def file_record(path):
    return {"bytes": path.stat().st_size, "sha256": sha256(path)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repo", type=Path, required=True)
    args = parser.parse_args()
    work, output, repo = (
        args.work.resolve(), args.output.resolve(), args.repo.resolve()
    )
    if output.exists():
        parser.error("--output must be a new directory; existing evidence is preserved")
    output.mkdir(parents=True)
    (output / "logs").mkdir()

    environment = os.environ.copy()
    environment.pop("PYTHONOPTIMIZE", None)
    environment.pop("PYTHONPATH", None)
    environment["PYTHONNOUSERSITE"] = "1"
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONUNBUFFERED"] = "1"
    environment["LC_ALL"] = "C.UTF-8"

    required_stages = [
        "unzip_outer", "unzip_base", "manifest_v57", "python_vendor",
        "compiler_version", "n8", "n9", "n10_core",
        "n11_phase1", "n11_phase2", "n11_phase3",
        "n11_m3_census", "n11_m3_reject_optimize",
        "n15_full", "n15_d0_census", "n15_d0_reject_optimize",
        "n15_d0_reject_partial", "n15_d0_reject_write_failure",
    ]
    for h in (6, 7):
        required_stages += [
            f"n15_h{h}_compile", f"n15_h{h}_positive",
            *(f"n15_h{h}_{kind}" for kind in BAD_INPUTS),
            f"n15_h{h}_fault_compile", f"n15_h{h}_forced_survivor",
        ]
    required_stages += ["n16", "tail"]

    report = {
        "schema": "erdos506-finite-reaudit-ci-v1",
        "status": "RUNNING",
        "started_utc": now(),
        "source_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "repository": os.environ.get("GITHUB_REPOSITORY"),
        "python": sys.version,
        "driver_sha256": sha256(Path(__file__).resolve()),
        "scope": [
            "n8", "n9", "n10_non_sat_core",
            "n11_three_phases_and_m3_census_links",
            "n15_full_fresh_and_independent_census_and_strict_controls",
            "n16", "uniform_tail",
        ],
        "not_run": {
            "n10_122_sat_cases": "separate certificate workflow",
            "n12": "fresh evidence already durable",
            "n13": "fresh evidence already durable",
            "Lean": "fresh evidence already durable",
        },
        "paths": {"work": str(work), "output": str(output), "repo": str(repo)},
        "required_stages": required_stages,
        "stages": [],
        "checks": {},
        "inputs": {},
        "retention": {
            "artifact_manifest": "ARTIFACTS.json",
            "excluded_work_manifest": "EXCLUDED_WORK_ARTIFACTS.json",
            "work_directory_included": False,
            "note": "No generated executable or unsafe symlink is a public artifact.",
        },
    }
    tracked_sources = {}
    source_before = {}
    base = None

    def save():
        write_json(output / "RESULTS.json", report)

    def check(name, condition, details=None):
        report["checks"][name] = {
            "status": "PASSED" if condition else "FAILED",
            "details": details,
        }
        save()
        if not condition:
            print("FINITE_CHECK_FAILURE " + name + " " +
                  json.dumps(details, sort_keys=True)[:12000], flush=True)
        require(condition, name)

    def run(name, command, cwd, markers=(), expected_rc=0,
            forbidden=(), kind="verification"):
        require(name not in {step["name"] for step in report["stages"]},
                "Duplicate stage: " + name)
        command = list(map(str, command))
        stdout_path = output / "logs" / (name + ".stdout.log")
        stderr_path = output / "logs" / (name + ".stderr.log")
        step = {
            "name": name, "kind": kind, "status": "RUNNING",
            "command": command, "cwd": str(cwd),
            "expected_returncode": expected_rc,
            "required_markers": list(markers),
            "forbidden_markers": list(forbidden),
            "started_utc": now(),
            "stdout": str(stdout_path.relative_to(output)),
            "stderr": str(stderr_path.relative_to(output)),
        }
        report["stages"].append(step)
        save()
        start = time.monotonic()
        print(f"FINITE_STAGE_START {name}", flush=True)
        try:
            with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
                result = subprocess.run(
                    command, cwd=cwd, env=environment,
                    stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                    check=False,
                )
            step["returncode"] = result.returncode
            text = (
                stdout_path.read_text(encoding="utf-8", errors="replace")
                + "\n"
                + stderr_path.read_text(encoding="utf-8", errors="replace")
            )
            require(result.returncode == expected_rc,
                    f"{name}: return code {result.returncode}, expected {expected_rc}")
            require(all(marker in text for marker in markers),
                    name + ": required marker absent")
            require(all(marker not in text for marker in forbidden),
                    name + ": forbidden success marker present")
            step["status"] = "PASSED"
            return text
        except BaseException as error:
            step["status"] = "FAILED"
            step["error"] = repr(error)
            raise
        finally:
            step["finished_utc"] = now()
            step["elapsed_seconds"] = round(time.monotonic() - start, 4)
            print(
                f"FINITE_STAGE_RESULT {name} {step['status']} "
                f"{step.get('returncode', 'NOT_AVAILABLE')}",
                flush=True,
            )
            for label, path in (("stdout", stdout_path), ("stderr", stderr_path)):
                if path.is_file():
                    if step["status"] != "PASSED":
                        with path.open("rb") as stream:
                            stream.seek(max(0, path.stat().st_size - 4000))
                            tail_bytes = stream.read(4000)
                        print(
                            f"FINITE_STAGE_{label.upper()}_TAIL {name} "
                            f"{tail_bytes!r}",
                            flush=True,
                        )
                    step[label + "_sha256"] = sha256(path)
                    step[label + "_bytes"] = path.stat().st_size
            save()

    def finish_source_receipt():
        if not tracked_sources:
            return
        after = {}
        for label, path in tracked_sources.items():
            after[label] = sha256(path) if path.is_file() else None
        changes = [
            label for label, old in source_before.items()
            if after.get(label) != old
        ]
        new_code = []
        if base is not None:
            original = {
                label.removeprefix("archive/")
                for label in source_before if label.startswith("archive/")
            }
            new_code = sorted(
                str(path.relative_to(base))
                for path in base.rglob("*")
                if path.is_file() and code_file(path)
                and str(path.relative_to(base)) not in original
            )
        write_json(output / "source-hashes-after.json", after)
        report["source_integrity"] = {
            "status": "PASSED" if not changes else "FAILED",
            "original_source_files": len(source_before),
            "changed_or_missing_original_sources": changes,
            "new_generated_code_files": new_code,
            "new_generated_code_files_are_not_original_source_changes": True,
        }

    def write_work_manifest():
        rows = []
        if work.exists():
            for path in sorted(work.rglob("*")):
                relative = str(path.relative_to(work))
                if path.is_symlink():
                    rows.append({
                        "path": relative, "kind": "symlink",
                        "target": os.readlink(path),
                    })
                elif path.is_file():
                    rows.append({
                        "path": relative, "kind": "regular_file",
                        "bytes": path.stat().st_size,
                        "executable": bool(path.stat().st_mode & 0o111),
                    })
        write_json(output / "EXCLUDED_WORK_ARTIFACTS.json", {
            "root": str(work),
            "reason": (
                "Work-only downloads, extracted package, generated executables "
                "and control workspaces are excluded from the evidence artifact."
            ),
            "entries": rows,
        })

    def write_artifact_manifest():
        rows = []
        for path in sorted(output.rglob("*")):
            require(not path.is_symlink(), "Symlink found in evidence output")
            if not path.is_file() or path.name == "ARTIFACTS.json":
                continue
            require(not (path.stat().st_mode & 0o111),
                    "Executable found in evidence output: " + str(path))
            rows.append({
                "path": str(path.relative_to(output)),
                **file_record(path),
            })
        write_json(output / "ARTIFACTS.json", {
            "schema": "erdos506-text-and-small-fixture-artifacts-v1",
            "manifest_self_excluded": True,
            "included": rows,
            "excluded_roots": [str(work)],
        })

    save()
    try:
        require(not sys.flags.optimize,
                "Run the driver without -O/-OO; optimized Python is not accepted")
        require(sys.version_info >= (3, 10), "Python 3.10 or later is required")
        require(repo.is_dir(), "--repo is not a directory")
        require(not work.exists(), "--work must be a new directory")
        require(work != output and work not in output.parents
                and output not in work.parents,
                "--work and --output must be separate, non-nested directories")
        for tool in ("unzip", "sha256sum", "bash", "g++"):
            require(shutil.which(tool), "Required executable absent: " + tool)
        work.mkdir(parents=True)
        (work / "bin").mkdir()

        outer = work / "Erdos506.zip"
        temporary = work / "Erdos506.zip.part"
        request = urllib.request.Request(
            RELEASE_URL, headers={"User-Agent": "erdos506-finite-reaudit-ci/1"}
        )
        started = now()
        with urllib.request.urlopen(request, timeout=120) as response:
            with temporary.open("wb") as stream:
                total = 0
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= OUTER_BYTES, "Oversized release download")
                    stream.write(chunk)
        require(total == OUTER_BYTES, "Release download length mismatch")
        require(sha256(temporary) == OUTER_SHA256,
                "Outer release ZIP SHA256 mismatch")
        temporary.replace(outer)
        report["inputs"]["outer_zip"] = {
            "url": RELEASE_URL, **file_record(outer),
            "download_started_utc": started, "download_finished_utc": now(),
            "zip_validation": validate_zip(outer),
        }
        save()
        outer_dir = work / "outer"
        run("unzip_outer", ["unzip", "-q", outer, "-d", outer_dir], work)
        nested = outer_dir / "Erdos506" / "packages" / "base.zip"
        require(nested.is_file(), "Authenticated outer ZIP has no expected base.zip")
        require(sha256(nested) == BASE_SHA256, "Nested base.zip SHA256 mismatch")
        report["inputs"]["base_zip"] = {
            **file_record(nested), "zip_validation": validate_zip(nested),
        }
        save()
        base_parent = work / "base"
        run("unzip_base", ["unzip", "-q", nested, "-d", base_parent], work)
        base = base_parent / BASE_NAME
        require(base.is_dir(), "Unexpected extracted base root")
        run("manifest_v57", ["sha256sum", "-c", "MANIFEST_V57.sha256"], base)

        actual_public = {name: sha256(repo / name) for name in PUBLIC_PINS}
        check("public_source_pins", actual_public == PUBLIC_PINS, actual_public)
        write_json(output / "public-source-pins.json", actual_public)
        for path in base.rglob("*"):
            if path.is_file() and code_file(path):
                tracked_sources["archive/" + str(path.relative_to(base))] = path
        for name in PUBLIC_PINS:
            tracked_sources["repository/" + name] = repo / name
        tracked_sources["driver"] = Path(__file__).resolve()
        source_before = {
            label: sha256(path) for label, path in tracked_sources.items()
        }
        write_json(output / "source-hashes-before.json", source_before)

        vendor = base / "third_party" / "python"
        require(vendor.is_dir(), "Vendored Python dependency directory absent")
        environment["PYTHONPATH"] = str(vendor)
        vendor_program = (
            "from pathlib import Path\n"
            "import sys, sympy, mpmath\n"
            "root = Path(sys.argv[1]).resolve()\n"
            "pairs = ((sympy, '1.14.0'), (mpmath, '1.3.0'))\n"
            "for module, expected in pairs:\n"
            "    actual = module.__version__\n"
            "    origin = Path(module.__file__).resolve()\n"
            "    if actual != expected or not origin.is_relative_to(root):\n"
            "        raise RuntimeError((module.__name__, actual, str(origin)))\n"
            "    print(module.__name__, actual, str(origin))\n"
            "print('PYTHON_CAS_VENDOR=PASSED')\n"
        )
        # No -I here: the authenticated vendor directory is supplied by PYTHONPATH.
        # -S excludes system site-packages for this dependency check only.
        run("python_vendor",
            [sys.executable, "-B", "-S", "-c", vendor_program, vendor],
            base, markers=("PYTHON_CAS_VENDOR=PASSED",))
        run("compiler_version", ["g++", "--version"], work)

        n8 = base / "n=8" / "01_COMPLETE_WORKING_PACKAGE"
        n9 = base / "n=9" / "01_COMPLETE_WORKING_PACKAGE"
        n10 = base / "n=10" / "01_COMPLETE_WORKING_PACKAGE"
        n11 = base / "n=11" / "01_COMPLETE_WORKING_PACKAGE"
        n15 = base / "n=15" / "01_COMPLETE_WORKING_PACKAGE"
        n15_support = n15 / "recovered_m6_full_independent"
        n16 = base / "n=16" / "01_REVIEW_READY_PACKAGE"
        tail = base / "n=17_and_above" / "01_REVIEW_READY_PACKAGE"

        run("n8", [sys.executable, "-B", "erdos506_f8_17_verify.py"], n8,
            markers=("EXACT CHECK PASSED",))
        run("n9", ["bash", "run_independent_proof.sh"], n9,
            markers=("Erdos #506 n=9 independent proof audit: PASSED; f(9)=25",))
        core = n10 / "run_dependency_free_core.sh"
        require(core.is_file(), "Exact n10 dependency-free entrypoint absent")
        report["inputs"]["n10_core_entrypoint"] = {
            "archive_relative_path": str(core.relative_to(base)),
            **file_record(core),
        }
        save()
        run("n10_core", ["bash", "run_dependency_free_core.sh"], n10,
            markers=("n=10 dependency-free persisted core: PASSED",))

        for number, script in (
            (1, "run_phase_1_B48_B53.sh"),
            (2, "run_phase_2_B54_B55.sh"),
            (3, "run_phase_3_B56.sh"),
        ):
            run(f"n11_phase{number}", ["bash", script], n11,
                markers=(f"PHASE {number} PASSED",))

        phase2_log = output / "n11-phase2-terminal-input.log"
        phase2_log.write_bytes(
            (output / "logs/n11_phase2.stdout.log").read_bytes()
            + b"\n--- SEPARATELY CAPTURED STDERR ---\n"
            + (output / "logs/n11_phase2.stderr.log").read_bytes()
        )
        m3 = repo / (REPLAY + "regenerate_n11_m3_supports.py")
        m3_json = output / "n11-m3-census.json"
        run("n11_m3_census", [
            sys.executable, "-I", "-B", m3, n11 / "02_B54_B55",
            "--terminal-log", phase2_log, "--json", m3_json,
        ], work, markers=(
            "N11_M3_COMPLETE_SUPPORT_CENSUS=PASSED orbits=7",
            "N11_M3_TERMINAL_LINKS=PASSED orbits=7",
        ))
        m3_result = read_json(m3_json)
        check("n11_m3_census_and_fresh_links", all((
            m3_result.get("status") == "PASSED",
            m3_result.get("census_status") == "PASSED",
            m3_result.get("terminal_coverage_status") == "PASSED",
            m3_result.get("labelled_block_systems_up_to_point_relabelling") == 15,
            m3_result.get("support_orbits") == 7,
            m3_result.get("fresh_terminal_log_checked") is True,
            m3_result.get("fresh_terminal_log_sha256") == sha256(phase2_log),
        )), m3_result)
        rejected_m3_json = work / "must-not-exist-m3-optimized.json"
        run("n11_m3_reject_optimize", [
            sys.executable, "-I", "-B", "-O", m3, n11 / "02_B54_B55",
            "--terminal-log", phase2_log, "--json", rejected_m3_json,
        ], work, expected_rc=1, markers=("Run without Python -O/-OO",),
            forbidden=("N11_M3_COMPLETE_SUPPORT_CENSUS=PASSED",),
            kind="harness_negative")
        check("n11_m3_optimized_has_no_result", not rejected_m3_json.exists())

        check("n15_d0_support_generator_pin",
              sha256(n15_support / "enumerate_h6_D0_design_orbits.cpp")
              == D0_SUPPORT_SOURCE_SHA256)
        n15_text = run("n15_full", [
            "bash", "run_independent_proof.sh", "--fresh", "--full-regenerate",
        ], n15, markers=(
            "PHASE 01 preterminal: PASSED",
            "PHASE 02 m=6 support/residue terminals: PASSED",
            "PHASE 03 h6=4 terminal: PASSED",
            "PHASE 04 h6=3 final chain: PASSED",
            "PHASE 05 m=7 chain: PASSED",
            "Erdos 506 h6 D0 all 13 five-family orbit terminals: PASSED",
            "Erdos #506 n=15 one-folder independent audit: PASSED; f(15)=85",
        ))
        # The authenticated full dispatcher emits this complete terminal block
        # twice. Validate both complete batches; duplicates must not replace a
        # missing terminal within either batch.
        terminal_batches, pending_terminals, malformed_terminal_lines = [], [], []
        terminal_end = "Erdos 506 h6 D0 all 13 five-family orbit terminals: PASSED"
        terminal_pattern = re.compile(
            r"t=(\d+) orbit=(\d+) candidate4=(\d+) exact4pack=(\d+) "
            r"nodes4=(\d+) nodesL=(\d+) line32=(\d+)"
        )
        for line in n15_text.splitlines():
            match = terminal_pattern.fullmatch(line)
            if match is not None:
                pending_terminals.append(tuple(map(int, match.groups())))
            elif line == terminal_end:
                terminal_batches.append(pending_terminals)
                pending_terminals = []
            elif line.startswith("t="):
                malformed_terminal_lines.append(line)
        expected_terminal_ids = (
            {(14, index) for index in range(9)}
            | {(15, 0), (16, 0), (16, 1), (17, 0)}
        )
        check("n15_all_13_fresh_terminals", (
            len(terminal_batches) == 2
            and not pending_terminals and not malformed_terminal_lines
            and all(
                len(batch) == 13
                and {(row[0], row[1]) for row in batch} == expected_terminal_ids
                and all(row[-1] == 0 for row in batch)
                for batch in terminal_batches
            )
        ), {
            "complete_batches": len(terminal_batches),
            "distinct_terminals_per_batch": 13,
            "row_fields": ["t", "orbit", "candidate4", "exact4pack",
                           "nodes4", "nodesL", "line32"],
            "batches": terminal_batches,
            "unclosed_rows": pending_terminals,
            "malformed_terminal_lines": malformed_terminal_lines,
        })

        d0_script = repo / (REPLAY + "run_n15_d0_census.py")
        d0_work = work / "n15-d0-census"
        run("n15_d0_census", [
            sys.executable, "-I", "-B", d0_script,
            "--package", n15_support, "--output", d0_work,
        ], work, markers=(
            "N15_D0_CENSUS_SUPPLEMENT=PASSED supports=14 labelled_families=1080 orbits=13",
        ))
        d0_result = read_json(d0_work / "status.json")
        check("n15_d0_complete_census", all((
            d0_result.get("status") == "PASSED",
            d0_result.get("support_orbits") == 14,
            d0_result.get("support_record_counts") == [0, 1, 1, 5, 1, 6],
            d0_result.get("allowed_five_blocks") == 221,
            d0_result.get("circle_permutations") == 48,
            d0_result.get("point_automorphisms") == 384,
            d0_result.get("labelled_families") == 1080,
            d0_result.get("five_family_orbits") == 13,
            d0_result.get("terminal_searches")
            == "NOT_RUN_BY_THIS_CENSUS_SUPPLEMENT",
        )), d0_result)

        # The public D0 wrapper builds binaries inside its output. Keep that
        # whole directory in work and export only explicitly allowed evidence.
        d0_public = output / "n15-d0-census"
        for path in sorted(d0_work.rglob("*")):
            if not path.is_file() or path.is_symlink():
                continue
            relative = path.relative_to(d0_work)
            allowed = (
                (len(relative.parts) == 1
                 and (path.suffix == ".log" or path.name == "status.json"))
                or (len(relative.parts) == 2
                    and relative.parts[0] == "supports" and path.suffix == ".bin")
                or (len(relative.parts) == 2
                    and relative.parts[0] == "families" and path.suffix == ".csv")
            )
            if allowed:
                destination = d0_public / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
                destination.chmod(0o644)

        rejected_d0 = work / "must-not-exist-d0-optimized"
        run("n15_d0_reject_optimize", [
            sys.executable, "-I", "-B", "-O", d0_script,
            "--package", n15_support, "--output", rejected_d0,
        ], work, expected_rc=1, markers=("Run without Python -O/-OO",),
            forbidden=("N15_D0_CENSUS_SUPPLEMENT=PASSED",),
            kind="harness_negative")
        check("n15_d0_optimized_has_no_result", not rejected_d0.exists())

        d0_binary = d0_work / "enumerate_five_families"
        run("n15_d0_reject_partial", [
            d0_binary, d0_work / "supports",
            work / "must-not-exist-d0-partial", "obsolete-partial-mode",
        ], work, expected_rc=2,
            markers=("usage: regenerate SUPPORT_DIR OUTPUT_DIR",),
            forbidden=("N15_D0_FRESH_FIVE_FAMILY_ENUMERATION=PASSED",),
            kind="harness_negative")
        check("n15_d0_partial_has_no_output",
              not (work / "must-not-exist-d0-partial").exists())

        require(Path("/dev/full").exists()
                and stat.S_ISCHR(Path("/dev/full").stat().st_mode),
                "/dev/full character device required for write-failure control")
        failed_output = work / "n15-d0-dev-full"
        failed_output.mkdir()
        (failed_output / "fresh_cube_t14.csv").symlink_to("/dev/full")
        run("n15_d0_reject_write_failure", [
            d0_binary, d0_work / "supports", failed_output,
        ], work, expected_rc=2, markers=("failed to flush family output",),
            forbidden=("N15_D0_FRESH_FIVE_FAMILY_ENUMERATION=PASSED",),
            kind="harness_negative")

        report["compiled_binaries"] = {
            "d0_supports": file_record(d0_work / "enumerate_supports"),
            "d0_five_families": file_record(d0_binary),
        }
        report["strict_fixture_inputs"] = {}
        report["fault_injections"] = {}
        for h in (6, 7):
            config = STRICT[h]
            source = repo / config["source"]
            binary = work / "bin" / f"check_h{h}_strict"
            marker = config["marker"]
            run(f"n15_h{h}_compile", [
                "g++", "-O3", "-std=c++17", source, "-o", binary,
            ], work, kind="compilation")
            report["compiled_binaries"][f"h{h}_strict"] = file_record(binary)
            strict_text = run(f"n15_h{h}_positive", [binary], n15_support,
                              markers=(marker,))
            rows = re.findall(
                r"^(D\d+p\d+) orbits=(\d+) residue_survivors=(\d+) nodes=(\d+)$",
                strict_text, re.M,
            )
            observed = {tag: int(count) for tag, count, _, _ in rows}
            check(f"n15_h{h}_strict_profile_counts", (
                len(rows) == len(config["counts"])
                and observed == config["counts"]
                and all(int(survivors) == 0 for _, _, survivors, _ in rows)
            ), {"profiles": observed, "total": sum(observed.values())})

            fixture_names = []
            for tag in config["counts"]:
                match = re.fullmatch(r"D(\d+)p(\d+)", tag)
                require(match is not None, "Invalid internal profile tag")
                defect, profile = match.groups()
                fixture_names.append(
                    f"h{h}_D{defect}_profile{profile}_orbits.bin"
                )
            report["strict_fixture_inputs"][f"h{h}"] = {
                name: file_record(n15_support / name) for name in fixture_names
            }
            save()

            for bad in BAD_INPUTS:
                fixture = output / "fixtures" / f"h{h}-{bad}"
                fixture.mkdir(parents=True)
                for name in fixture_names:
                    destination = fixture / name
                    shutil.copyfile(n15_support / name, destination)
                    destination.chmod(0o644)
                target = fixture / config["nonempty"]
                data = bytearray(target.read_bytes())
                require(len(data) >= 16 and len(data) % 16 == 0,
                        "Malformed genuine input for negative control")
                if bad == "missing":
                    (fixture / config["first"]).unlink()
                elif bad == "truncated":
                    target.write_bytes(data[:-1])
                elif bad == "wrong_count":
                    target.write_bytes(data + data[-16:])
                elif bad == "bad_mask":
                    data[0] = 1 << h
                    target.write_bytes(data)
                elif bad == "duplicate":
                    duplicate_file = fixture / config["duplicate"]
                    original = duplicate_file.read_bytes()
                    require(len(original) >= 32, "No two-record duplicate fixture")
                    duplicate_file.write_bytes(
                        original[:16] + original[:16] + original[32:]
                    )
                elif bad == "bad_terminator":
                    data[15] = 0
                    target.write_bytes(data)
                elif bad == "bad_shape":
                    data[:15] = bytes(15)
                    target.write_bytes(data)
                else:
                    raise RuntimeError("Unknown malformed-input control")
                run(f"n15_h{h}_{bad}", [binary], fixture, expected_rc=2,
                    markers=(BAD_MESSAGES[bad],), forbidden=(marker,),
                    kind="malformed_input_negative")

            original_source = source.read_text(encoding="utf-8")
            needle = "bool yes=dfs(P,0);"
            require(original_source.count(needle) == 1,
                    "Survivor injection point is not unique")
            fault_source = (
                "// TEST ONLY: force a survivor to test the rejection path.\n"
                "// This file is never used for a mathematical verification.\n"
                + original_source.replace(needle, "bool yes=true;")
            )
            fault_dir = output / "test-only"
            fault_dir.mkdir(exist_ok=True)
            fault_cpp = fault_dir / f"h{h}_forced_survivor.cpp"
            fault_cpp.write_text(fault_source, encoding="utf-8")
            difference = "".join(difflib.unified_diff(
                original_source.splitlines(keepends=True),
                fault_source.splitlines(keepends=True),
                fromfile=config["source"],
                tofile=str(fault_cpp.relative_to(output)),
            ))
            (fault_dir / f"h{h}_forced_survivor.diff").write_text(
                difference, encoding="utf-8"
            )
            fault_binary = work / "bin" / f"check_h{h}_forced_survivor"
            report["fault_injections"][f"h{h}"] = {
                "kind": "test_only_forced_search_return",
                "original_source_sha256": sha256(source),
                "fault_source": str(fault_cpp.relative_to(output)),
                "fault_source_sha256": sha256(fault_cpp),
                "replacement": [needle, "bool yes=true;"],
            }
            run(f"n15_h{h}_fault_compile", [
                "g++", "-O3", "-std=c++17", fault_cpp, "-o", fault_binary,
            ], work, kind="test_only_compilation")
            report["compiled_binaries"][f"h{h}_fault"] = file_record(fault_binary)
            run(f"n15_h{h}_forced_survivor", [fault_binary], n15_support,
                expected_rc=2, markers=("residue survivors found",),
                forbidden=(marker,), kind="forced_survivor_negative")

        run("n16", [sys.executable, "-B", "verify_erdos506_f16_99.py"], n16,
            markers=("n=16 exact-arithmetic certificate: PASSED",))
        run("tail", [
            sys.executable, "-B", "verify_erdos506_global_n_ge_17.py",
        ], tail, markers=("all large-carrier arithmetic cells",))

        check("fourteen_malformed_controls", sum(
            step["kind"] == "malformed_input_negative"
            and step["status"] == "PASSED"
            for step in report["stages"]
        ) == 14)
        check("two_forced_survivor_controls", sum(
            step["kind"] == "forced_survivor_negative"
            and step["status"] == "PASSED"
            for step in report["stages"]
        ) == 2)
        observed_names = [step["name"] for step in report["stages"]]
        check("required_stage_inventory", (
            len(observed_names) == len(required_stages) == 42
            and set(observed_names) == set(required_stages)
            and all(step["status"] == "PASSED" for step in report["stages"])
        ), {"required": len(required_stages), "completed": len(observed_names)})

        finish_source_receipt()
        check("original_sources_unchanged",
              report["source_integrity"]["status"] == "PASSED",
              report["source_integrity"])
        check("release_archives_unchanged",
              sha256(outer) == OUTER_SHA256 and sha256(nested) == BASE_SHA256)
        require(all(item["status"] == "PASSED"
                    for item in report["checks"].values()),
                "At least one validation check failed")
        write_work_manifest()
        report.update(status="PASSED", finished_utc=now())
        save()
        (output / "REPORT.md").write_text(
            "# Fresh finite computational replay\n\n"
            "Status: **PASSED**. All 42 required command stages completed, "
            "all additional validation checks passed, and all original code "
            "sources and both authenticated release archives remained unchanged.\n\n"
            "The replay covered n=8, n=9, the n=10 dependency-free core, "
            "all three n=11 phases, and a fresh seven-orbit M3 census linked "
            "to this run's phase-2 terminal output. It also covered the full "
            "five-phase n=15 regeneration, all 13 distinct D0 terminal searches "
            "in each of the dispatcher's two emitted complete batches, an "
            "independent D0 census of 14 supports and 1,080 labelled families "
            "in 13 orbits, the separately compiled strict h6/h7 helpers, "
            "14 malformed-input controls, two test-only forced-survivor "
            "controls, n=16, and the uniform tail.\n\n"
            "The D0 census supplement and the full terminal replay have "
            "separate receipts. Test-only fault sources are explicitly "
            "labelled and were never used for a positive verification.\n\n"
            "This is a replay of the stated computational scope. It does not "
            "replace the project's written coverage arguments or assert a "
            "new complete geometric or Lean formalization. The separate "
            "122-case n=10 SAT certificate workflow, and the already durable "
            "n=12, n=13, and Lean replays, were not repeated here.\n\n"
            "See RESULTS.json for commands, return codes, source and log "
            "hashes, scope, control results, and CI provenance. ARTIFACTS.json "
            "lists retained logs and small evidence files. "
            "EXCLUDED_WORK_ARTIFACTS.json lists work-only files; generated "
            "executables, extracted packages, and the /dev/full symlink "
            "are excluded from the evidence artifact.\n",
            encoding="utf-8",
        )
        write_artifact_manifest()
        print("FINITE_REAUDIT_CI=PASSED required_stages=42")
        return 0
    except BaseException as error:
        report.update(
            status="FAILED", finished_utc=now(), error=repr(error)
        )
        (output / "FAILURE.txt").write_text(
            traceback.format_exc(), encoding="utf-8"
        )
        try:
            finish_source_receipt()
        except BaseException as receipt_error:
            report["source_receipt_error"] = repr(receipt_error)
        try:
            write_work_manifest()
        except BaseException as manifest_error:
            report["work_manifest_error"] = repr(manifest_error)
        successful_report = output / "REPORT.md"
        if successful_report.exists():
            successful_report.unlink()
        save()
        try:
            write_artifact_manifest()
        except BaseException as manifest_error:
            report["artifact_manifest_error"] = repr(manifest_error)
            save()
        print("FINITE_REAUDIT_CI=FAILED: " + repr(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
