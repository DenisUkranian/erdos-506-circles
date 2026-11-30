#!/usr/bin/env python3
"""Exercise dispatcher boundaries with tiny explicit stand-ins, without running SAT/Lean.

The mock-success checks establish argument forwarding and dispatcher behavior,
not a mathematical proof. Production proof verification remains a separate run.
"""
from pathlib import Path
from io import BytesIO
import argparse
import ast
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--outer', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
outer = args.outer.resolve()
records = []
env = dict(os.environ)
for key in ['ERDOS506_LEAN_SOURCE', 'ERDOS506_LEAN_WORK_DIR', 'PYTHONOPTIMIZE']:
    env.pop(key, None)
env['PYTHONDONTWRITEBYTECODE'] = '1'

def run_case(name, command, success, environment=env):
    result = subprocess.run(command, text=True, capture_output=True, env=environment, timeout=15)
    ok = result.returncode == 0 if success else result.returncode != 0
    if not ok:
        raise RuntimeError(f'{name}: unexpected exit {result.returncode}: {result.stdout} {result.stderr}')
    if not success and ('ERDOS506_FULL_REPLAY=PASSED' in result.stdout or
                        'ERDOS506_FRESH_CRITICAL_REPLAY=PASSED' in result.stdout):
        raise RuntimeError(f'{name}: incomplete replay emitted global success')
    records.append({'case': name, 'expected_success': success, 'returncode': result.returncode,
                    'stdout': result.stdout, 'stderr': result.stderr})
    return result

for script, options in [('verify.py', ['--full']), ('verify_fresh_critical.py', [])]:
    ast.parse((outer / script).read_text(), filename=script)
    result = run_case(script + ':missing_source', [sys.executable, '-B', str(outer / script), *options], False)
    assert '--lean-source' in result.stdout + result.stderr
    run_case(script + ':python_optimized', [sys.executable, '-O', '-B', str(outer / script), *options], False)

with tempfile.TemporaryDirectory(prefix='e506_formal_gate_') as temporary:
    fixture = Path(temporary)
    for name in ['verify.py', 'verify_fresh_critical.py']:
        shutil.copy2(outer / name, fixture / name)
    source = fixture / 'prepared_source'
    source.mkdir()
    work = fixture / 'worktree'
    formal = fixture / 'formal'
    formal.mkdir()
    stub = formal / 'verify.py'
    audits = fixture / 'audits/base'
    audits.mkdir(parents=True)
    (audits / 'n14.log').write_text('ERDOS506_FORMAL_REPLAY=PASSED\nN14_INDEPENDENT_FORMAL_AUDIT=PASSED\n')
    helper = ('import pathlib,runpy,sys; '
              'ns=runpy.run_path(sys.argv[1]); '
              'f=ns["verify_formal"]; '
              'f.__globals__["R"]=pathlib.Path(sys.argv[2]); '
              'f(pathlib.Path(sys.argv[3]),pathlib.Path(sys.argv[4]),True)')
    helper_cmd = [sys.executable, '-B', '-c', helper, str(fixture / 'verify.py'),
                  str(fixture), str(source), str(work)]
    fresh_cmd = [sys.executable, '-B', str(fixture / 'verify_fresh_critical.py'),
                 '--lean-source', str(source), '--lean-work-dir', str(work), '--lean-fresh']
    for name, code in [
        ('zero_exit_without_marker', "print('Completed. Evidence: retained transcript')\n"),
        ('nonzero_exit_with_marker', "print('ERDOS506_FORMAL_REPLAY=PASSED')\nraise SystemExit(7)\n"),
        ('wrong_marker_line', "print('XERDOS506_FORMAL_REPLAY=PASSED')\n"),
    ]:
        stub.write_text(code)
        run_case('full_formal_helper:' + name, helper_cmd, False)
        run_case('fresh_critical:' + name, fresh_cmd, False)
    stub.unlink()
    run_case('full_formal_helper:missing_formal_bundle', helper_cmd, False)
    run_case('fresh_critical:missing_formal_bundle', fresh_cmd, False)
    stub.write_text("import json,sys\nfrom pathlib import Path\n"
                    "Path(__file__).with_name('received_args.json').write_text(json.dumps(sys.argv[1:]))\n"
                    "print('ERDOS506_FORMAL_REPLAY=PASSED')\n")
    run_case('full_formal_helper:explicit_forwarding', helper_cmd, True)
    expected = ['--source', str(source), '--work-dir', str(work), '--fresh']
    assert json.loads((formal / 'received_args.json').read_text()) == expected
    packages = fixture / 'packages'
    packages.mkdir()
    with zipfile.ZipFile(packages / 'base.zip', 'w') as archive:
        for n, marker in [(9, 'Erdos #506 n=9 independent proof audit: PASSED; f(9)=25'),
                          (10, 'Erdos #506 n=10 full replay: PASSED; f(10)=33')]:
            path = f'BASE/n={n}/01_COMPLETE_WORKING_PACKAGE/run_independent_proof.sh'
            info = zipfile.ZipInfo(path)
            info.create_system = 3
            info.external_attr = 0o100755 << 16
            archive.writestr(info, '#!/bin/sh\nprintf "%s\\n" "' + marker + '"\n')
        # A regression must fail if the fresh dispatcher calls withdrawn n14.
        for name in ['run_fast_final_n14.sh', 'run_extended_final_n14.sh']:
            archive.writestr('BASE/n=14/01_COMPLETE_WORKING_PACKAGE/' + name, 'exit 64\n')
    result = run_case('fresh_critical:explicit_forwarding_and_dispatch', fresh_cmd, True)
    assert 'ERDOS506_FRESH_CRITICAL_REPLAY=PASSED' in result.stdout.splitlines()
    assert json.loads((formal / 'received_args.json').read_text()) == expected
    env_source = dict(env, ERDOS506_LEAN_SOURCE=str(source), ERDOS506_LEAN_WORK_DIR=str(work))
    run_case('fresh_critical:environment_forwarding',
             [sys.executable, '-B', str(fixture / 'verify_fresh_critical.py')], True, env_source)
    assert json.loads((formal / 'received_args.json').read_text()) == expected[:-1]

report = {'status': 'PASS', 'scope': 'Dispatcher integration only; explicit mock formal/SAT processes are not proof evidence.',
          'checks': records}
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(json.dumps(report, indent=2) + '\n')
print(f'DISPATCHER_FORMAL_GATE_REGRESSIONS=PASSED checks={len(records)}')
