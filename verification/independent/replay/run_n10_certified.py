#!/usr/bin/env python3
"""Portable canonical n=10 sweep with native DRAT and CakeML LRAT checks.

The three mathematical input sources are pinned by SHA-256. The supplied
native tool binaries are recorded by SHA-256 and tested with positive and
negative controls. --case selects a partial run and can never emit the full
122-case success marker. Existing output directories are never overwritten.
"""
from __future__ import annotations
import argparse
import copy
from contextlib import contextmanager
import fcntl
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

PINS = {
    'generate_erdos506_n10_max5_circle_cnf.py': 'd79345f50626befa9d491e60ccb25c281891846151c12859669946dfa4992ec2',
    'verify_erdos506_n10_max5_circle_AA_exact.py': '1fa2e528a88e65088118ff9a1e171ddd1543e55bf431c2ab797313bc4ee59604',
    'verify_erdos506_n10_max5_circle_AB_exact.py': '7ef4a631a11a1bcab406c56919456ba2290cf6d4e18ad2b57bcd2436a9714c43',
}
BUILD_REFERENCES = {
    'cadical': {'repository': 'https://github.com/arminbiere/cadical',
                'commit': 'f13d74439a5b5c963ac5b02d05ce93a8098018b8', 'version': '2.1.3'},
    'proof_checkers': {'repository': 'https://github.com/marijnheule/drat-trim',
                       'commit': '2e3b2dc0ecf938addbd779d42877b6ed69d9a985',
                       'role': 'DRAT validation and LRAT conversion only'},
    'cake_lpr': {'repository': 'https://github.com/tanyongkiam/cake_lpr',
                 'commit': '033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2',
                 'HOL4': '9783a49979c94c401ff8c0e51b2eefae7ea95ae3',
                 'CakeML': '665f9b21712ad093e10a404ccc2f78e64a34aeef'},
}
CAKE_SUCCESS = b's VERIFIED UNSAT\n'
CAKE_REJECTION_PREFIXES = (b'c Checking failed at line:',
                           b'c empty clause not derived at end of proof',
                           b'c Input file:')

def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()

@contextmanager
def preserved_proof_directory(work):
    temporary = Path(tempfile.mkdtemp(prefix='proof-work-', dir=work))
    try:
        yield temporary
    except BaseException:
        # Failed/interrupted certificates remain available for an exact retry.
        raise
    else:
        shutil.rmtree(temporary)

def main() -> int:
    if sys.flags.optimize:
        raise SystemExit('Run without Python -O/-OO or PYTHONOPTIMIZE; canonical source checks must remain enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path, required=True,
                        help='The extracted n=10/01_COMPLETE_WORKING_PACKAGE directory')
    parser.add_argument('--cadical', type=Path, required=True)
    parser.add_argument('--drat-trim', type=Path, required=True)
    parser.add_argument('--lrat-check', type=Path, required=True,
                        help='Official cake_lpr executable; option name retained for compatibility')
    parser.add_argument('--cake-heap-mib', type=int, default=512)
    parser.add_argument('--cake-stack-mib', type=int, default=128)
    parser.add_argument('--output', type=Path, required=True, help='A new, nonexistent output directory')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--seed', type=int, help='Optional CaDiCaL seed; omitted preserves its default')
    parser.add_argument('--trim-first', action='store_true',
                        help='Verify and trim DRAT first, then check the smaller proof while generating LRAT')
    parser.add_argument('--proof-lock', type=Path,
                        help='Shared lock for serial certificate checks; default is inside --output')
    parser.add_argument('--case', action='append', default=[],
                        help='One exact case ID, e.g. AA_n5_1_b4_24; repeat for a partial subset')
    args = parser.parse_args()
    package = args.package.resolve()
    output = args.output.resolve()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if args.cake_heap_mib < 1 or args.cake_stack_mib < 1:
        parser.error('CakeML heap and stack limits must be positive')
    if args.seed is not None and not 0 <= args.seed <= 2_000_000_000:
        parser.error('--seed must lie in the pinned CaDiCaL range 0..2000000000')
    if output.exists():
        parser.error('--output must not already exist')
    for name, expected in PINS.items():
        source = package / name
        if not source.is_file() or digest(source) != expected:
            parser.error('canonical source is missing or has a different SHA-256: ' + name)
    binaries = {'cadical': args.cadical.resolve(), 'drat_trim': args.drat_trim.resolve(),
                'lrat_check': args.lrat_check.resolve()}
    for name, binary in binaries.items():
        if not binary.is_file() or not os.access(binary, os.X_OK):
            parser.error('missing executable ' + name + ': ' + str(binary))
    inventory = {}
    for branch in ('AA', 'AB'):
        source = package / f'verify_erdos506_n10_max5_circle_{branch}_exact.py'
        spec = importlib.util.spec_from_file_location('canonical_cases_' + branch, source)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        listing = module.exhaustive_cases()
        if len(listing) != 61 or len({name for name, _ in listing}) != 61:
            raise RuntimeError('unexpected canonical branch inventory: ' + branch)
        for name, extra in listing:
            inventory[branch + '_' + name] = (branch, name, extra)
    if len(inventory) != 122:
        raise RuntimeError('canonical inventory does not contain 122 distinct cases')
    selected = list(inventory) if not args.case else list(args.case)
    if len(set(selected)) != len(selected) or any(case not in inventory for case in selected):
        parser.error('--case values must be distinct canonical case IDs')
    full = not args.case
    output.mkdir(parents=True, exist_ok=False)
    proof_lock = args.proof_lock.resolve() if args.proof_lock else output/'proof-check.lock'
    proof_lock.parent.mkdir(parents=True, exist_ok=True)
    solver_options = [] if args.seed is None else ['--seed='+str(args.seed)]
    cake_options = ['--CML_HEAP_SIZE='+str(args.cake_heap_mib),
                    '--CML_STACK_SIZE='+str(args.cake_stack_mib)]
    environment = os.environ.copy()
    environment.pop('PYTHONOPTIMIZE', None)
    environment.update(PYTHONNOUSERSITE='1', PYTHONDONTWRITEBYTECODE='1')
    lock = threading.Lock()
    state = {'status': 'RUNNING', 'scope': 'full_122' if full else 'partial_explicit_cases',
             'started_utc': now(), 'package': str(package), 'canonical_source_sha256': PINS,
             'build_references': BUILD_REFERENCES,
             'binary_sha256': {name: digest(path) for name, path in binaries.items()},
             'binary_paths': {name: str(path) for name, path in binaries.items()},
             'jobs': args.jobs, 'solver_case_options': solver_options, 'trim_first': args.trim_first,
             'lrat_checker_kind': 'cake_lpr', 'lrat_checker_options': cake_options,
             'lrat_acceptance_contract': {'returncode': 0, 'stdout_exact': CAKE_SUCCESS.decode(),
                                          'stderr_empty': True},
             'proof_lock_path': str(proof_lock),
             'failed_proof_retention': 'preserved in the case proof-work directory; never auto-cleaned on failure',
             'expected_case_count': len(selected), 'expected_cases': selected,
             'controls': [], 'cases': {}}

    def save():
        temporary = output / 'status.json.tmp'
        temporary.write_text(json.dumps(state, indent=2) + '\n')
        temporary.replace(output / 'status.json')

    def publish(item):
        with lock:
            state['cases'][item['id']] = copy.deepcopy(item)
            save()

    def command(name, argv, work, expected_code, marker, *, cake_expect=None):
        started = time.monotonic()
        log = work / (name + '.log')
        error_log = work / (name + '.stderr.log')
        with log.open('wb') as stream, error_log.open('wb') as errors:
            result = subprocess.run(list(map(str, argv)), cwd=package, env=environment,
                                    stdout=stream, stderr=errors)
        stdout, stderr = log.read_bytes(), error_log.read_bytes()
        contents = stdout.decode(errors='replace')
        # DRAT-trim prefixes progress/status lines with carriage returns.
        # splitlines preserves the old universal-newline status interpretation.
        ok = result.returncode == expected_code and (marker is None or marker in contents.splitlines())
        cake_accepted = result.returncode == 0 and stdout == CAKE_SUCCESS and not stderr
        if cake_expect is True:
            ok = cake_accepted
        elif cake_expect is False:
            # Zero also means rejection for this executable. Require its actual
            # diagnostic; a crash or resource error is not a passing control.
            ok = result.returncode == 0 and not stdout and stderr.startswith(CAKE_REJECTION_PREFIXES)
            ok = ok and CAKE_SUCCESS.strip() not in stderr
        record = {'name': name, 'command': list(map(str, argv)), 'returncode': result.returncode,
                  'expected_returncode': expected_code, 'required_marker': marker,
                  'status': 'PASSED' if ok else 'FAILED',
                  'elapsed_seconds': round(time.monotonic() - started, 4),
                  'log': str(log.relative_to(output)), 'log_sha256': digest(log),
                  'stdout_log': str(log.relative_to(output)), 'stdout_sha256': digest(log),
                  'stderr_log': str(error_log.relative_to(output)), 'stderr_sha256': digest(error_log)}
        if cake_expect is not None:
            record.update(checker_kind='cake_lpr', expected_acceptance=cake_expect,
                          accepted=cake_accepted,
                          stdout_exact_required=CAKE_SUCCESS.decode() if cake_expect else '',
                          stderr_empty_required=cake_expect)
        return record

    save()
    control = output / 'controls'
    control.mkdir()
    (control / 'sat.cnf').write_text('p cnf 2 2\n1 2 0\n-1 2 0\n')
    (control / 'unsat.cnf').write_text('p cnf 1 2\n1 0\n-1 0\n')
    (control / 'bad.drat').write_text('0\n')
    (control / 'bad.lrat').write_text('3 0 1 2 0\n')
    (control / 'duplicate-unit-sat.cnf').write_text('p cnf 1 2\n1 0\n1 0\n')
    (control / 'false-empty-one-hint.lrat').write_text('3 0 1 0\n')
    (control / 'false-empty-no-hint.lrat').write_text('3 0 0\n')
    (control / 'false-prefix-epoch.lrat').write_text('3 1 0 1 -2 0\n4 0 1 0\n')
    sat, drat, lrat = binaries['cadical'], binaries['drat_trim'], binaries['lrat_check']
    cake = [lrat, *cake_options]
    controls = [
        ('solver_sat', [sat, control/'sat.cnf'], 10, 's SATISFIABLE', None),
        ('solver_duplicate_unit_sat', [sat, control/'duplicate-unit-sat.cnf'], 10, 's SATISFIABLE', None),
        ('solver_unsat', [sat, control/'unsat.cnf', control/'valid.drat'], 20, 's UNSATISFIABLE', None),
        ('drat_valid', [drat, control/'unsat.cnf', control/'valid.drat', '-L', control/'valid.lrat'], 0, 's VERIFIED', None),
        ('lrat_valid', [*cake, control/'unsat.cnf', control/'valid.lrat'], 0, 's VERIFIED UNSAT', True),
        ('drat_rejects_fabrication', [drat, control/'sat.cnf', control/'bad.drat'], 1, 's NOT VERIFIED', None),
        ('lrat_rejects_fabrication', [*cake, control/'sat.cnf', control/'bad.lrat'], 0, None, False),
        ('lrat_rejects_false_empty_one_hint', [*cake, control/'duplicate-unit-sat.cnf', control/'false-empty-one-hint.lrat'], 0, None, False),
        ('lrat_rejects_false_empty_no_hint', [*cake, control/'duplicate-unit-sat.cnf', control/'false-empty-no-hint.lrat'], 0, None, False),
        ('lrat_rejects_prefix_epoch', [*cake, control/'duplicate-unit-sat.cnf', control/'false-prefix-epoch.lrat'], 0, None, False),
        ('trim_valid', [drat, control/'unsat.cnf', control/'valid.drat', '-l', control/'valid.core.drat', '-C'], 0, 's VERIFIED', None),
        ('trim_core_to_lrat', [drat, control/'unsat.cnf', control/'valid.core.drat', '-L', control/'core.lrat'], 0, 's VERIFIED', None),
        ('lrat_core_valid', [*cake, control/'unsat.cnf', control/'core.lrat'], 0, 's VERIFIED UNSAT', True),
        ('trim_rejects_fabrication', [drat, control/'sat.cnf', control/'bad.drat', '-l', control/'bad.core.drat', '-C'], 1, 's NOT VERIFIED', None),
    ]
    for name, argv, code, marker, expectation in controls:
        record = command(name, argv, control, code, marker, cake_expect=expectation)
        state['controls'].append(record)
        save()
        if record['status'] != 'PASSED':
            state.update(status='FAILED', finished_utc=now(), error='tool control failed: ' + name)
            save()
            print('N10_TOOL_CONTROL_FAILED=' + name, flush=True)
            print(json.dumps(record, indent=2), flush=True)
            print('CONTROL_STDOUT=' + repr((output/record['stdout_log']).read_bytes()[-8000:]), flush=True)
            print('CONTROL_STDERR=' + repr((output/record['stderr_log']).read_bytes()[-8000:]), flush=True)
            return 1

    def verify_case(identifier):
        branch, name, extra = inventory[identifier]
        work = output / identifier
        work.mkdir()
        cnf = work / 'instance.cnf'
        item = {'id': identifier, 'branch': branch, 'name': name, 'status': 'RUNNING',
                'started_utc': now(), 'steps': []}
        publish(item)
        started = time.monotonic()

        def checked(step, argv, code, marker, *, cake_expect=None):
            record = command(step, argv, work, code, marker, cake_expect=cake_expect)
            item['steps'].append(record)
            publish(item)
            if record['status'] != 'PASSED':
                raise RuntimeError(step + ' failed; no UNSAT conclusion is accepted')

        try:
            checked('generate', [sys.executable, '-I', '-B', package/'generate_erdos506_n10_max5_circle_cnf.py',
                                cnf, '--ordinary-pair', branch, *extra], 0, None)
            item.update(cnf_sha256=digest(cnf), cnf_bytes=cnf.stat().st_size)
            with preserved_proof_directory(work) as temporary:
                item['proof_workspace'] = str(temporary.relative_to(output))
                proof = Path(temporary) / 'proof.drat'
                certificate = Path(temporary) / 'proof.lrat'
                checked('solve', [sat, cnf, proof, *solver_options], 20, 's UNSATISFIABLE')
                item['drat'] = {'sha256':digest(proof),'bytes':proof.stat().st_size,
                                'retention':'preserved pending successful certificate checks'}
                publish(item)
                waited = time.monotonic()
                with proof_lock.open('a+b') as serial:
                    fcntl.flock(serial.fileno(), fcntl.LOCK_EX)
                    item['proof_lock_wait_seconds'] = round(time.monotonic()-waited,4)
                    if args.trim_first:
                        core = Path(temporary)/'core.drat'
                        checked('drat_trim_core', [drat, cnf, proof, '-l', core, '-C'], 0, 's VERIFIED')
                        item['core_drat'] = {'sha256':digest(core),'bytes':core.stat().st_size,
                                             'retention':'checked again and converted to LRAT before removal'}
                        checked('drat_check', [drat, cnf, core, '-L', certificate], 0, 's VERIFIED')
                    else:
                        checked('drat_check', [drat, cnf, proof, '-L', certificate], 0, 's VERIFIED')
                    checked('lrat_check', [*cake, cnf, certificate], 0, 's VERIFIED UNSAT', cake_expect=True)
                item['drat'] = {'sha256': digest(proof), 'bytes': proof.stat().st_size,
                                'retention': 'verified then removed; regenerate with this canonical case'}
                item['lrat'] = {'sha256': digest(certificate), 'bytes': certificate.stat().st_size}
                compressed = Path(temporary) / 'proof.lrat.gz'
                with certificate.open('rb') as src, compressed.open('wb') as raw:
                    with gzip.GzipFile(filename='', mode='wb', fileobj=raw, compresslevel=3, mtime=0) as dst:
                        shutil.copyfileobj(src, dst, 1 << 20)
                item['lrat'].update(compressed_sha256=digest(compressed), compressed_bytes=compressed.stat().st_size)
                if compressed.stat().st_size <= 20 * (1 << 20):
                    destination = work / 'proof.lrat.gz'
                    shutil.copyfile(compressed, destination)
                    item['lrat'].update(retention='retained compressed sample', path=str(destination.relative_to(output)))
                else:
                    item['lrat'].update(retention='verified then removed; regenerate with this canonical case', path=None)
            item.update(status='PASSED', regeneration_case_argument=identifier,
                        proof_workspace_retention='removed only after all required proof checks passed')
        except Exception as error:
            item.update(status='FAILED', error=repr(error),
                        failed_proof_workspace_preserved='proof_workspace' in item)
        item.update(finished_utc=now(), elapsed_seconds=round(time.monotonic()-started, 4))
        (work / 'result.json').write_text(json.dumps(item, indent=2) + '\n')
        publish(item)
        print(identifier, item['status'], item['elapsed_seconds'], flush=True)
        return item

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(verify_case, identifier) for identifier in selected]
        results = [future.result() for future in as_completed(futures)]
    changed = [name for name, expected in PINS.items() if digest(package/name) != expected]
    ok = len(results) == len(selected) and all(result['status'] == 'PASSED' for result in results) and not changed
    state.update(status='PASSED' if ok else 'FAILED', finished_utc=now(), changed_canonical_sources=changed,
                 completed_cases=len(results), passed_cases=sum(result['status']=='PASSED' for result in results))
    save()
    marker = 'N10_CERTIFIED_FULL_122' if full else 'N10_CERTIFIED_PARTIAL'
    print(marker + '=' + state['status'] + ' checked=' + str(len(results)), flush=True)
    return 0 if ok else 1

if __name__ == '__main__':
    raise SystemExit(main())
