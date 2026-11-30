#!/usr/bin/env python3
"""Fresh n=9/n=10 replay and the mandatory independent formal replacement.

The legacy n=14 rooted computation is withdrawn. This entrypoint never calls
it or treats retained n=14 logs as a proof of the fourteen-point result.
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Verification requires Python assertions; do not use -O or PYTHONOPTIMIZE.')

R = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def root_of(directory):
    roots = [p for p in directory.iterdir() if p.is_dir()]
    require(len(roots) == 1, f'Expected one archive root in {directory}: {roots}')
    return roots[0]


def run(command, cwd, marker):
    print('+', ' '.join(map(str, command)), flush=True)
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end='')
    require(result.returncode == 0, f'Command failed with exit {result.returncode}: {command}')
    require(marker in result.stdout.splitlines(), f'Missing live success marker: {marker}')
    require(not re.search(r'\b(?:timeouts?|timed)\s*[=:]\s*[1-9][0-9]*', result.stdout, re.I),
            'A timeout was reported; this is not a completed negative proof')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-source', type=Path, default=os.environ.get('ERDOS506_LEAN_SOURCE'))
    parser.add_argument('--lean-work-dir', type=Path, default=os.environ.get('ERDOS506_LEAN_WORK_DIR'),
                        help='Isolated formal worktree; reuse is validated by formal/verify.py')
    parser.add_argument('--lean-fresh', action='store_true',
                        help='Also request leanchecker --fresh after the mandatory formal checks')
    args = parser.parse_args()
    require(args.lean_source is not None,
            'Fresh critical verification requires --lean-source PATH (or ERDOS506_LEAN_SOURCE). '
            'The legacy n=14 computation is withdrawn; see formal/README.md.')
    source = args.lean_source.resolve()
    require(source.is_dir(), f'Missing prepared Lean source: {source}')
    verifier = R / 'formal/verify.py'
    require(verifier.is_file(), f'Missing formal verifier: {verifier}')
    formal_command = [sys.executable, '-B', str(verifier), '--source', str(source)]
    if args.lean_work_dir is not None:
        formal_command += ['--work-dir', str(args.lean_work_dir.resolve())]
    if args.lean_fresh:
        formal_command.append('--fresh')
    # Fail before the long SAT replay if the required formal replacement is
    # unavailable, unsuccessful, or does not actually finish its live checks.
    run(formal_command, R, 'ERDOS506_FORMAL_REPLAY=PASSED')
    with tempfile.TemporaryDirectory(prefix='erdos506_fresh_') as temporary:
        destination = Path(temporary) / 'base'
        destination.mkdir()
        # ZipFile.extractall() silently drops executable modes. The canonical
        # full replay also uses unzip, preserving nested shell-runner modes.
        subprocess.run(['unzip', '-q', str(R / 'packages/base.zip'), '-d', str(destination)], check=True)
        base = root_of(destination)
        run(['bash', 'run_independent_proof.sh'], base / 'n=9/01_COMPLETE_WORKING_PACKAGE',
            'Erdos #506 n=9 independent proof audit: PASSED; f(9)=25')
        run(['bash', 'run_independent_proof.sh'], base / 'n=10/01_COMPLETE_WORKING_PACKAGE',
            'Erdos #506 n=10 full replay: PASSED; f(10)=33')
    print('N14_PROOF=INDEPENDENT_LEAN_ENDPOINT; withdrawn legacy computation is not dispatched')
    print('ERDOS506_FRESH_CRITICAL_REPLAY=PASSED')


if __name__ == '__main__':
    main()
