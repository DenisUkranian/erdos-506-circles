#!/usr/bin/env python3
"""Replay the frozen archive's n12 and all 13 guarded n15 orbit terminals."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re
import shutil
import stat
import subprocess
import threading
import time
import zipfile

EXPECTED = '851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--archive', type=Path, required=True)
parser.add_argument('--work-dir', type=Path, required=True)
parser.add_argument('--output-dir', type=Path, required=True)
parser.add_argument('--copy-report-to', type=Path, required=True)
args = parser.parse_args()
archive, work, output, copy_to = [x.resolve() for x in
                                [args.archive, args.work_dir, args.output_dir, args.copy_report_to]]
output.mkdir(parents=True, exist_ok=True)
digest = hashlib.sha256(archive.read_bytes()).hexdigest()
if digest != EXPECTED:
    raise SystemExit(f'Frozen archive hash mismatch: {digest}')
work.mkdir(parents=True, exist_ok=False)
lock = threading.Lock()
started = time.monotonic()
report = {'status': 'RUNNING', 'archive_sha256': digest, 'archive_bytes': archive.stat().st_size,
          'archive': str(archive), 'fresh_extraction': str(work),
          'scope': 'Fresh final-package n12 complete replay and all 13 guarded n15 orbit terminals only.',
          'stages': []}

def save():
    temporary = output / 'STATUS.json.tmp'
    temporary.write_text(json.dumps(report, indent=2) + '\n')
    temporary.replace(output / 'STATUS.json')

save()

def extract(path, destination):
    destination.mkdir()
    with zipfile.ZipFile(path) as package:
        names = package.namelist()
        if len(names) != len(set(names)) or package.testzip() is not None:
            raise RuntimeError('Damaged or duplicate-member archive: ' + str(path))
        for info in package.infolist():
            pure = PurePosixPath(info.filename)
            if pure.is_absolute() or '..' in pure.parts or stat.S_ISLNK(info.external_attr >> 16):
                raise RuntimeError('Unsafe ZIP member: ' + info.filename)
    subprocess.run(['unzip', '-q', str(path), '-d', str(destination)], check=True)
    roots = [p for p in destination.iterdir() if p.is_dir()]
    if len(roots) != 1:
        raise RuntimeError('Expected one package root: ' + str(destination))
    return roots[0]

outer = extract(archive, work / 'outer')
n12_zip, base_zip = outer / 'packages/n12.zip', outer / 'packages/base.zip'
n12 = extract(n12_zip, work / 'n12')
base = extract(base_zip, work / 'base')
n15 = base / 'n=15/01_COMPLETE_WORKING_PACKAGE/recovered_m6_full_independent'
source15 = n15 / 'verify_h6_D0_all_five_orbit_terminals.cpp'
report['nested_sha256'] = {name: hashlib.sha256(path.read_bytes()).hexdigest()
                           for name, path in [('n12.zip', n12_zip), ('base.zip', base_zip)]}
report['n15_source_sha256'] = hashlib.sha256(source15.read_bytes()).hexdigest()
save()

def stage(name, command, cwd, marker=None):
    record = {'name': name, 'status': 'RUNNING', 'command': command, 'cwd': str(cwd),
              'log': name + '.log'}
    with lock:
        report['stages'].append(record)
        save()
    start = time.monotonic()
    with (output / record['log']).open('w') as stream:
        result = subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT)
    text = (output / record['log']).read_text()
    marker_ok = marker is None or marker in text.splitlines()
    with lock:
        record.update(returncode=result.returncode, elapsed_seconds=round(time.monotonic()-start, 3),
                      required_marker=marker, marker_found=marker_ok,
                      status='PASS' if result.returncode == 0 and marker_ok else 'FAIL')
        save()
    print(name, record['status'], record['returncode'], record['elapsed_seconds'], flush=True)
    if record['status'] != 'PASS':
        raise RuntimeError('Packaged stage failed: ' + name)
    return text


def check12():
    stage('n12_complete', ['bash', 'run_full.sh', '--regenerate'], n12,
          'ERDOS506_N12_COMPLETE=PASSED f12=51 proof=restored_melchior_complete_domain')
    reports = list((n12 / 'verification_runs').glob('*/REPORT.json'))
    if len(reports) != 1:
        raise RuntimeError('Expected exactly one new n12 run report')
    data = json.loads(reports[0].read_text())
    if data.get('status') != 'PASS' or data.get('frontier_only') is not False:
        raise RuntimeError('n12 did not complete the supported full proof path')
    shutil.copy2(reports[0], output / 'n12_phase_report.json')
    return {'status': 'PASS', 'phases': len(data['phases']), 'frontier_only': False,
            'historical_fixed_order_terminals_used': data['historical_fixed_order_terminals_used']}


def check15():
    binary = work / 'n15_all_orbits'
    stage('n15_compile', ['g++', '-O3', '-std=c++17', str(source15), '-o', str(binary)], n15)
    text = stage('n15_all_13_orbits', [str(binary)], n15,
                 'Erdos 506 h6 D0 all 13 five-family orbit terminals: PASSED')
    rows = re.findall(r'^t=(\d+) orbit=(\d+) .* line32=(\d+)$', text, re.M)
    expected = {17: 1, 16: 2, 15: 1, 14: 9}
    actual = {}
    for t, orbit, line32 in rows:
        if line32 != '0':
            raise RuntimeError('A surviving line layer was reported')
        actual.setdefault(int(t), []).append(int(orbit))
    if actual != {t: list(range(n)) for t, n in expected.items()}:
        raise RuntimeError('Incomplete/duplicate canonical orbit census: ' + str(actual))
    return {'status': 'PASS', 'canonical_orbit_counts': expected, 'total_orbits': len(rows),
            'all_line32': 0, 'source_compiled_from_final_archive': True}

failures = []
with ThreadPoolExecutor(max_workers=2) as executor:
    futures = {executor.submit(check12): 'n12', executor.submit(check15): 'n15'}
    for future in as_completed(futures):
        name = futures[future]
        try:
            result = future.result()
        except Exception as error:
            result = {'status': 'FAIL', 'error': repr(error)}
            failures.append(name)
        with lock:
            report[name] = result
            save()
with lock:
    report.update(status='FAIL' if failures else 'PASS',
                  elapsed_seconds=round(time.monotonic()-started, 3))
    save()
copy_to.mkdir(parents=True, exist_ok=True)
for path in output.iterdir():
    if path.is_file() and path.suffix in {'.json', '.log', '.py'}:
        shutil.copy2(path, copy_to / path.name)
print('FINAL_PACKAGE_SELECTED_REPLAY=' + report['status'], flush=True)
raise SystemExit(bool(failures))
