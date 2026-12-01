#!/usr/bin/env python3
"""Test only verify_repository.sh path forwarding, using a synthetic ZIP.

This test copies the actual wrapper into an isolated temporary fixture. Its
synthetic archive contains no mathematics, solver or Lean development: the
dummy full dispatcher only checks the absolute paths it receives. Wrapper
success markers are captured, not presented as mathematical verification.
"""

from pathlib import Path
from zipfile import ZipFile, ZIP_STORED
import hashlib
import json
import os
import shutil
import subprocess
import tempfile


DUMMY_DISPATCHER = r'''
import argparse
import json
import os
from pathlib import Path

parser = argparse.ArgumentParser(description="Synthetic path-forwarding fixture only")
parser.add_argument("--full", action="store_true")
parser.add_argument("--lean-source", default=os.environ.get("ERDOS506_LEAN_SOURCE"))
parser.add_argument("--lean-work-dir", default=os.environ.get("ERDOS506_LEAN_WORK_DIR"))
args = parser.parse_args()
if args.full:
    observed = {"lean_source": args.lean_source, "lean_work_dir": args.lean_work_dir}
    expected = json.loads(os.environ["ERDOS506_PATH_TEST_EXPECTED"])
    if observed != expected:
        raise SystemExit("Synthetic path mismatch: " + json.dumps({
            "observed": observed, "expected": expected}))
    if not args.lean_source or not Path(args.lean_source).is_absolute():
        raise SystemExit("Synthetic fixture requires an absolute source path")
    if args.lean_work_dir is not None and not Path(args.lean_work_dir).is_absolute():
        raise SystemExit("Synthetic fixture requires an absolute work directory")
    observed["dispatcher_cwd"] = str(Path.cwd())
    observed["scope"] = "argument forwarding only; no mathematical verification"
    Path(os.environ["ERDOS506_PATH_TEST_CAPTURE"]).write_text(json.dumps(observed))
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    repository = Path(__file__).resolve().parents[2]
    actual_wrapper = repository / "verify_repository.sh"
    require(actual_wrapper.is_file(), f"missing actual wrapper: {actual_wrapper}")
    results = []
    with tempfile.TemporaryDirectory(prefix="erdos506-path-forwarding-") as temporary:
        fixture = Path(temporary)
        copied_repo = fixture / "synthetic repository"
        verification = copied_repo / "verification"
        verification.mkdir(parents=True)
        wrapper = copied_repo / "verify_repository.sh"
        shutil.copyfile(actual_wrapper, wrapper)
        archive = verification / "Erdos506.zip"
        with ZipFile(archive, "w", compression=ZIP_STORED) as package:
            package.writestr("Erdos506/verify.py", DUMMY_DISPATCHER)
            for name in ("verify_v102.py", "verify_v103.py"):
                package.writestr("Erdos506/" + name,
                                 "# Synthetic path-forwarding fixture; no mathematics.\n")
        (verification / "Erdos506.zip.sha256").write_text(
            hashlib.sha256(archive.read_bytes()).hexdigest() + "  Erdos506.zip\n")
        caller = fixture / "caller directory"
        caller.mkdir()
        relative_source = "source trees/prepared lean checkout"
        relative_work = "future work directories/isolated worktree"
        (caller / relative_source).mkdir(parents=True)
        absolute_source = fixture / "absolute paths" / "prepared source"
        absolute_source.mkdir(parents=True)
        absolute_work = fixture / "absolute paths" / "future work directory"
        source_abs = str((caller / relative_source).resolve())
        work_abs = str((caller / relative_work).resolve())

        def run(name, arguments, *, env_values=None, expected=None, error_text=None):
            environment = os.environ.copy()
            # No inherited external replay source or user Python configuration is
            # allowed to turn this fixture into a real verification invocation.
            for key in ("ERDOS506_LEAN_SOURCE", "ERDOS506_LEAN_WORK_DIR",
                        "PYTHONPATH", "PYTHONHOME"):
                environment.pop(key, None)
            environment["PYTHONNOUSERSITE"] = "1"
            environment["PYTHONDONTWRITEBYTECODE"] = "1"
            environment.update(env_values or {})
            capture = fixture / (name + ".json")
            environment["ERDOS506_PATH_TEST_CAPTURE"] = str(capture)
            environment["ERDOS506_PATH_TEST_EXPECTED"] = json.dumps(expected)
            invocation = subprocess.run(["bash", str(wrapper), *arguments], cwd=caller,
                                        env=environment, text=True, capture_output=True,
                                        timeout=30)
            if error_text is not None:
                require(invocation.returncode == 2,
                        f"{name}: expected argument error 2, got {invocation.returncode}: "
                        f"{invocation.stderr}")
                require(error_text in invocation.stderr,
                        f"{name}: missing argument error text: {invocation.stderr}")
                require(not capture.exists(), f"{name}: invalid arguments reached dispatcher")
            else:
                require(invocation.returncode == 0,
                        f"{name}: wrapper failed: {invocation.stderr}\n{invocation.stdout}")
                require(capture.is_file(), f"{name}: full dummy dispatcher did not execute")
                observed = json.loads(capture.read_text())
                require({key: observed[key] for key in expected} == expected,
                        f"{name}: captured paths differ from expected")
                dispatched_from = Path(observed["dispatcher_cwd"])
                require(dispatched_from.name == "Erdos506"
                        and dispatched_from != caller and dispatched_from != copied_repo,
                        f"{name}: fixture did not exercise the temporary-directory change")
            results.append({"case": name, "status": "PASS"})

        run("relative_cli_spaces",
            ["--full", "--lean-source", relative_source, "--lean-work-dir", relative_work],
            expected={"lean_source": source_abs, "lean_work_dir": work_abs})
        run("absolute_cli_spaces",
            ["--full", "--lean-source", str(absolute_source),
             "--lean-work-dir", str(absolute_work)],
            expected={"lean_source": str(absolute_source.resolve()),
                      "lean_work_dir": str(absolute_work.resolve())})
        run("relative_environment_fallback", ["--full"],
            env_values={"ERDOS506_LEAN_SOURCE": relative_source,
                        "ERDOS506_LEAN_WORK_DIR": relative_work},
            expected={"lean_source": source_abs, "lean_work_dir": work_abs})
        run("absolute_source_environment_fallback", ["--full"],
            env_values={"ERDOS506_LEAN_SOURCE": str(absolute_source)},
            expected={"lean_source": str(absolute_source.resolve()), "lean_work_dir": None})
        run("cli_overrides_unused_empty_environment",
            ["--full", "--lean-source", relative_source, "--lean-work-dir", relative_work],
            env_values={"ERDOS506_LEAN_SOURCE": "", "ERDOS506_LEAN_WORK_DIR": ""},
            expected={"lean_source": source_abs, "lean_work_dir": work_abs})
        run("cli_source_with_environment_work_dir",
            ["--full", "--lean-source", relative_source],
            env_values={"ERDOS506_LEAN_WORK_DIR": relative_work},
            expected={"lean_source": source_abs, "lean_work_dir": work_abs})

        for option in ("--lean-source", "--lean-work-dir"):
            label = option.removeprefix("--").replace("-", "_")
            run(label + "_missing", ["--full", option],
                error_text="Missing or empty path value")
            run(label + "_empty", ["--full", option, ""],
                error_text="Missing or empty path value")
            run(label + "_followed_by_option", [option, "--full"],
                error_text="Missing or empty path value")
        run("missing_source_fallback", ["--full"],
            error_text="Full replay requires --lean-source PATH")
        run("empty_source_fallback", ["--full"],
            env_values={"ERDOS506_LEAN_SOURCE": ""},
            error_text="Full replay requires --lean-source PATH")
        run("empty_work_dir_fallback", ["--full", "--lean-source", relative_source],
            env_values={"ERDOS506_LEAN_WORK_DIR": ""},
            error_text="ERDOS506_LEAN_WORK_DIR must not be empty")

    print(json.dumps({"status": "PASS", "scope": "repository wrapper argument forwarding",
                      "fixture": "synthetic ZIP; no solvers or Lean development",
                      "mathematical_verification": False,
                      "cases": results}, indent=2))


if __name__ == "__main__":
    main()
