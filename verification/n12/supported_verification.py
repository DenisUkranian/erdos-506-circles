#!/usr/bin/env python3
"""Fresh supported verification path. No historical transcript can close a case."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

R = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frontier-only', action='store_true',
                        help='Check the corrected inherited frontier only; never emits the complete theorem marker')
    parser.add_argument('--json', type=Path, help='Optional copy of the completed run report')
    args = parser.parse_args()
    if not args.frontier_only:
        for name in ['verify_complete_domain.py', 'verify_complete_terminals.py']:
            if not (R / name).is_file():
                raise SystemExit('INCOMPLETE_REPAIR: required independent proof stage is missing: ' + name)
    tag = time.strftime('%Y%m%dT%H%M%SZ', time.gmtime()) + f'-{os.getpid()}'
    output = R / 'verification_runs' / tag
    output.mkdir(parents=True, exist_ok=False)
    report = {'status': 'RUNNING', 'started_at': time.time(), 'frontier_only': args.frontier_only,
              'historical_fixed_order_terminals_used': False, 'phases': []}
    environment = os.environ.copy()
    environment.pop('PYTHONOPTIMIZE', None)
    def persist():
        encoded = json.dumps(report, indent=2) + '\n'
        temporary = output / 'REPORT.json.tmp'
        temporary.write_text(encoded)
        temporary.replace(output / 'REPORT.json')
    def phase(name, command):
        started = time.monotonic()
        record = {'name': name, 'status': 'RUNNING'}
        report['phases'].append(record)
        persist()
        log = output / (name + '.log')
        print('N12_PHASE_START=' + name, flush=True)
        with log.open('w') as stream:
            completed = subprocess.run(command, cwd=R, env=environment,
                                       stdout=stream, stderr=subprocess.STDOUT)
        record.update(returncode=completed.returncode, seconds=round(time.monotonic()-started, 3),
                      status='PASS' if completed.returncode == 0 else 'FAIL', log=log.name)
        persist()
        text = log.read_text()
        print(text[-12000:].rstrip(), flush=True)
        if completed.returncode:
            raise RuntimeError(f'Verification phase {name} failed (exit {completed.returncode}); see {log}')
    python = [sys.executable, '-I', '-B']
    try:
        phase('manifest', python + [str(R / 'verify_manifest.py')])
        with tempfile.TemporaryDirectory(prefix='erdos506-n12-local-') as temporary:
            binary = Path(temporary) / 'root_allowable'
            phase('compile_local_solver', ['g++', '-O3', '-std=c++20',
                                         str(R / 'local/root_allowable.cpp'), '-o', str(binary)])
            phase('local_classification', python + [str(R / 'local/verify_local_certificates.py'),
                                                   '--solver', str(binary)])
        phase('degree_regeneration', python + [str(R / 'verify_degree_regeneration.py')])
        phase('additional_local_row_relevance', python + [str(R / 'local/verify_aggregate_domain.py'), str(R)])
        phase('restored_frontier', python + [str(R / 'verify_restored_melchior.py'),
                                           '--json', str(output / 'RESTORED_FRONTIER.json')])
        if not args.frontier_only:
            phase('complete_domain', python + [str(R / 'verify_complete_domain.py'),
                                              '--json', str(output / 'COMPLETE_DOMAIN.json')])
            phase('complete_terminals', python + [str(R / 'verify_complete_terminals.py'),
                                                 '--output-dir', str(output / 'complete_terminal_files'),
                                                 '--json', str(output / 'COMPLETE_TERMINALS.json')])
        phase('upper_bound', python + [str(R / 'verify_upper_bound.py')])
        report.update(status='PASS', elapsed_seconds=round(time.time()-report['started_at'], 3))
        persist()
        if args.json:
            args.json.write_text(json.dumps(report, indent=2) + '\n')
        if args.frontier_only:
            print('ERDOS506_N12_REPAIRED_FRONTIER=PASSED profiles=25 vectors=37850')
        else:
            print('ERDOS506_N12_COMPLETE=PASSED f12=51 proof=restored_melchior_complete_domain')
        return 0
    except BaseException as error:
        report.update(status='FAIL', error=str(error), elapsed_seconds=round(time.time()-report['started_at'], 3))
        persist()
        raise


if __name__ == '__main__':
    raise SystemExit(main())
