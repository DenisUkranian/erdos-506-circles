#!/usr/bin/env python3
"""Check v1.0.3 packaging, retired entrypoints and failure-handling regressions.

This is a structural/regression audit. Formal bundle presence and retained
logs do not replace the live Lean build required by the full replay.
"""
from __future__ import annotations
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

if not __debug__:
    raise SystemExit('Verification requires Python assertions; do not use -O or PYTHONOPTIMIZE.')

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    require((ROOT / 'VERSION.txt').read_text().strip() == 'v1.0.3', 'Wrong archive version')
    formal = ROOT / 'formal'
    required_formal = (
        'verify.py', 'README.md', 'import-only.patch', 'import-only-verification.json',
        'LICENSE-Wrona-Apache-2.0.txt', 'overlay/IndependentEndpointAudit.lean',
        'overlay/N12Axioms.lean', 'overlay/Erdos506/Audit/N12Euclidean.lean',
        'overlay/Erdos506/Audit/N12Lower.lean', 'overlay/Erdos506/Audit/RestoredKappa.lean',
    )
    for name in required_formal:
        path = formal / name
        require(path.is_file() and path.stat().st_size > 0, f'Missing formal bundle file: {name}')
    print('FORMAL_BUNDLE_PRESENCE=PASSED; live formal verification is a separate required full stage')
    environment = dict(os.environ)
    environment.pop('ERDOS506_LEAN_SOURCE', None)
    environment.pop('ERDOS506_LEAN_WORK_DIR', None)
    environment['PYTHONDONTWRITEBYTECODE'] = '1'
    for script, arguments in (('verify.py', ['--full']), ('verify_fresh_critical.py', [])):
        result = subprocess.run([sys.executable, '-B', str(ROOT / script), *arguments],
                                text=True, capture_output=True, env=environment, timeout=10)
        require(result.returncode != 0 and '--lean-source' in result.stdout + result.stderr,
                f'{script} must reject full verification without a prepared Lean source')
        require('ERDOS506_FULL_REPLAY=PASSED' not in result.stdout and
                'ERDOS506_FRESH_CRITICAL_REPLAY=PASSED' not in result.stdout,
                f'{script} falsely certified an incomplete replay')
    print('FORMAL_SOURCE_REQUIRED=PASSED')
    with tempfile.TemporaryDirectory(prefix='erdos506_v103_') as temporary:
        target = Path(temporary)
        extracted = target / 'base'
        extracted.mkdir()
        subprocess.run(['unzip', '-q', str(ROOT / 'packages/base.zip'), '-d', str(extracted)], check=True)
        roots = [p for p in extracted.iterdir() if p.is_dir()]
        require(len(roots) == 1, f'Expected one base root: {roots}')
        base = roots[0]
        for name in ('run_independent_proof.sh', 'run_dependency_free_core.sh'):
            script = base / 'n=10/01_COMPLETE_WORKING_PACKAGE' / name
            require(os.access(script, os.X_OK), f'Lost executable mode: {script}')
        print('N10_EXECUTABLE_EXTRACTION=PASSED')
        n14 = base / 'n=14/01_COMPLETE_WORKING_PACKAGE'
        retired = (
            ['bash', str(n14 / 'run_fast_final_n14.sh')],
            ['bash', str(n14 / 'run_extended_final_n14.sh')],
            [sys.executable, '-B', str(n14 / 'sigma1/verify_sigma1_coverage_and_logs.py')],
        )
        for command in retired:
            result = subprocess.run(command, text=True, capture_output=True, timeout=10)
            require(result.returncode == 64, f'Retired n14 entrypoint must exit 64: {command}')
            require('NONCERTIFYING_N14_LEGACY' in result.stderr and 'PASSED' not in result.stdout,
                    f'Retired n14 entrypoint emitted a misleading result: {command}')
        print('N14_RETIRED_ENTRYPOINTS_REJECTED=PASSED count=3')
        quota = n14 / 'top_level/scan_10251_quota.py'
        result = subprocess.run([sys.executable, '-B', str(quota)], text=True, capture_output=True,
                                env=dict(environment, ROOT_QUOTA13='/bin/false'), timeout=30)
        require(result.returncode != 0, 'A failed solver must never prove impossibility')
        require('SUMMARY dead 17' not in result.stdout and 'verification failed' in result.stderr,
                'Quota scanner accepted unsuccessful solver output')
        print('N14_FAILED_SOLVER_REJECTED=PASSED; cyclic-order coverage remains withdrawn')
        n15 = base / 'n=15/01_COMPLETE_WORKING_PACKAGE/recovered_m6_full_independent'
        binary = target / 'n15_guarded'
        subprocess.run(['g++', '-O2', '-std=c++17',
                        str(n15 / 'verify_h6_D0_all_five_orbit_terminals.cpp'), '-o', str(binary)], check=True)
        first_name = 'h6_D0_t17_orbit_reps.txt'
        first = (n15 / first_name).read_text()
        mutations = {
            'missing': None,
            'empty': '',
            'malformed_decimal': first.replace(',', 'junk,', 1),
            'empty_field': first.replace(',', ',,', 1),
            'duplicate_id': ','.join(['0'] * 17) + '\n',
        }
        for name, content in mutations.items():
            case = target / ('n15_' + name)
            case.mkdir()
            if content is not None:
                (case / first_name).write_text(content)
            result = subprocess.run([str(binary)], cwd=case, text=True, capture_output=True, timeout=15)
            require(result.returncode == 6 and 'ERROR:' in result.stderr and 'PASSED' not in result.stdout,
                    f'n15 orbit input guard accepted {name}: {result.stdout} {result.stderr}')
        truncated = target / 'n15_truncated'
        truncated.mkdir()
        shutil.copy2(n15 / first_name, truncated / first_name)
        second_name = 'h6_D0_t16_orbit_reps.txt'
        (truncated / second_name).write_text((n15 / second_name).read_text().splitlines()[0] + '\n')
        result = subprocess.run([str(binary)], cwd=truncated, text=True, capture_output=True, timeout=30)
        require(result.returncode == 6 and 'expected 2, read 1' in result.stderr and 'PASSED' not in result.stdout,
                'n15 orbit input guard accepted a truncated census')
        print('N15_MISSING_MALFORMED_AND_TRUNCATED_INPUT_REJECTED=PASSED count=6')
    with zipfile.ZipFile(ROOT / 'packages/n12.zip') as archive:
        require(not any('/__pycache__/' in n or n.endswith('.pyc') for n in archive.namelist()),
                'The corrected n12 source package contains a Python cache')
    print('ERDOS506_V103_AUDIT=PASSED')


if __name__ == '__main__':
    main()
