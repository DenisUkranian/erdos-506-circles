#!/usr/bin/env python3
"""Reproduce the pinned Erdős 506 Lean audit with explicit import-only changes."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

SOURCE = 'https://github.com/rafalwronapl/erdos506-review-package-2026-08-16.git'
COMMIT = 'f647646e77e48c10cf7928d5203214b520537506'
MATHLIB_COMMIT = 'c5ea00351c28e24afc9f0f84379aa41082b1188f'
LEAN_COMMIT = 'd024af099ca4bf2c86f649261ebf59565dc8c622'
PATCH_SHA256 = '1653b84a8ff6914c1d05067f56b6d4d753343fd7c3242966f29657202bdef905'
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
SUCCESS_MARKER = 'ERDOS506_FORMAL_REPLAY=PASSED'


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    input_group = parser.add_mutually_exclusive_group(required=True)
    input_group.add_argument('--checkout', type=Path,
                        help='Fresh checkout directory, or a previous checkout made by this script')
    input_group.add_argument('--source', type=Path,
                             help='Prepared pinned upstream repository; its proof files are left unchanged')
    parser.add_argument('--work-dir', type=Path,
                        help='Isolated worktree directory for --source (otherwise a sibling directory is used)')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--fresh', action='store_true',
                        help='Also replay the Canonical environment through leanchecker --fresh')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if args.work_dir and not args.source:
        parser.error('--work-dir requires --source')
    bundle = Path(__file__).resolve().parent
    patch = bundle / 'import-only.patch'
    patch_hash = hashlib.sha256(patch.read_bytes()).hexdigest()
    if patch_hash != PATCH_SHA256:
        raise RuntimeError('The import-only patch differs from the audited patch')
    prepared_source = args.source.resolve() if args.source else None
    if prepared_source:
        source_commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'],
                                               cwd=prepared_source, text=True).strip()
        if source_commit != COMMIT:
            raise RuntimeError(f'Source is at {source_commit}, expected {COMMIT}')
        if not (prepared_source / 'formalization/.lake/packages').is_dir():
            raise RuntimeError('--source requires the pinned dependencies and Mathlib cache to be prepared')
        checkout = (args.work_dir or prepared_source.parent /
                    f'erdos506-verified-{COMMIT[:8]}-{patch_hash[:8]}').resolve()
        if checkout == prepared_source:
            raise RuntimeError('The isolated worktree must differ from --source')
    else:
        checkout = args.checkout.resolve()
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    logs = bundle / 'runs' / stamp
    logs.mkdir(parents=True)
    env = dict(os.environ)
    env['LEAN_NUM_THREADS'] = str(args.jobs)
    record = {'source': SOURCE, 'commit': COMMIT, 'jobs': args.jobs,
              'prepared_source': str(prepared_source) if prepared_source else None,
              'isolated_checkout': str(checkout),
              'fresh_requested': args.fresh, 'stages': []}

    def save() -> None:
        (logs / 'validation.json').write_text(json.dumps(record, indent=2) + '\n')

    def run(name: str, command: list[str], cwd: Path | None = None) -> str:
        print(name, flush=True)
        start = time.monotonic()
        destination = logs / (name + '.log')
        with destination.open('w') as out:
            result = subprocess.run(command, cwd=cwd, env=env, stdout=out,
                                    stderr=subprocess.STDOUT)
        record['stages'].append({'name': name, 'command': command,
                                 'exit_code': result.returncode,
                                 'seconds': round(time.monotonic() - start, 3)})
        save()
        if result.returncode:
            raise RuntimeError(f'{name} exited {result.returncode}; inspect {destination}')
        return destination.read_text()

    if not checkout.exists():
        if prepared_source:
            run('create-isolated-worktree',
                ['git', 'worktree', 'add', '--detach', str(checkout), COMMIT], prepared_source)
        else:
            run('clone', ['git', 'clone', SOURCE, str(checkout)])
            run('pin', ['git', 'checkout', '--detach', COMMIT], checkout)
    actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=checkout,
                                     text=True).strip()
    if actual != COMMIT:
        raise RuntimeError(f'Checkout is at {actual}, expected {COMMIT}; no files were reset')
    record['patch_sha256'] = patch_hash
    reverse = subprocess.run(['git', 'apply', '--reverse', '--check', str(patch)],
                             cwd=checkout, capture_output=True)
    if reverse.returncode:
        run('apply-import-patch', ['git', 'apply', str(patch)], checkout)
    expected = json.loads((bundle / 'import-only-verification.json').read_text())
    modified = set(subprocess.check_output(['git', 'diff', 'HEAD', '--name-only', '--no-ext-diff'],
                                           cwd=checkout, text=True).splitlines())
    if modified != {entry['path'] for entry in expected}:
        raise RuntimeError('Unexpected tracked modifications in checkout')
    for entry in expected:
        content = (checkout / entry['path']).read_bytes()
        imports, body = content.split(b'\n\n', 1)
        original = subprocess.check_output(['git', 'show', COMMIT + ':' + entry['path']],
                                           cwd=checkout)
        original_imports, original_body = original.split(b'\n\n', 1)
        if original_imports.decode() != entry['old_imports']:
            raise RuntimeError('Unexpected frozen import block: ' + entry['path'])
        if imports.decode() != entry['new_imports']:
            raise RuntimeError('Imports differ from the explicit patch: ' + entry['path'])
        if body != original_body:
            raise RuntimeError('Proof/body differs from the frozen Git blob: ' + entry['path'])
        if hashlib.sha256(body).hexdigest() != entry['body_sha256']:
            raise RuntimeError('Proof/body bytes differ: ' + entry['path'])
    record['all_original_proof_bodies_unchanged'] = True

    formal = checkout / 'formalization'
    if prepared_source:
        lake_dir = formal / '.lake'
        lake_dir.mkdir(exist_ok=True)
        packages = lake_dir / 'packages'
        source_packages = prepared_source / 'formalization/.lake/packages'
        if packages.exists():
            if packages.resolve() != source_packages.resolve():
                raise RuntimeError('Existing worktree uses a different dependency cache')
        else:
            packages.symlink_to(source_packages.resolve(), target_is_directory=True)
        source_build = prepared_source / 'formalization/.lake/build'
        if source_build.is_dir() and not (lake_dir / 'build').exists():
            shutil.copytree(source_build, lake_dir / 'build')
    for overlay_file in (bundle / 'overlay').rglob('*.lean'):
        destination = formal / overlay_file.relative_to(bundle / 'overlay')
        if destination.exists() and destination.read_bytes() != overlay_file.read_bytes():
            raise RuntimeError(f'Refusing to overwrite a different wrapper: {destination}')
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(overlay_file, destination)
    version = run('lean-version', ['lake', 'env', 'lean', '--version'], formal)
    if 'version 4.30.0,' not in version or 'commit ' + LEAN_COMMIT not in version:
        raise RuntimeError('This reproduction requires the pinned Lean 4.30.0 toolchain')
    record['lean_version'] = version.strip()
    if not prepared_source:
        run('mathlib-cache', ['lake', 'exe', 'cache', 'get'], formal)
    manifest = json.loads((formal / 'lake-manifest.json').read_text())
    dependency_commits = {}
    for dependency in manifest['packages']:
        if dependency['type'] != 'git':
            raise RuntimeError('Unexpected non-Git dependency in the pinned manifest')
        dependency_dir = formal / manifest['packagesDir'] / dependency['name']
        actual_dependency = subprocess.check_output(
            ['git', 'rev-parse', 'HEAD'], cwd=dependency_dir, text=True).strip()
        if actual_dependency != dependency['rev']:
            raise RuntimeError(f"Dependency {dependency['name']} is not at its pinned commit")
        clean = subprocess.run(['git', 'diff', 'HEAD', '--exit-code', '--quiet', '--no-ext-diff'],
                               cwd=dependency_dir)
        if clean.returncode:
            raise RuntimeError(f"Dependency {dependency['name']} has tracked modifications")
        dependency_commits[dependency['name']] = actual_dependency
    if dependency_commits.get('mathlib') != MATHLIB_COMMIT:
        raise RuntimeError('The manifest does not pin the audited Mathlib commit')
    record['dependency_commits'] = dependency_commits
    record['mathlib_commit'] = dependency_commits['mathlib']
    run('build', ['lake', 'build', 'Erdos506.Audit.N12Euclidean',
                  'Erdos506.Canonical'], formal)
    outputs = []
    for name, filename in [('n12-axioms', 'N12Axioms.lean'),
                           ('canonical-axioms', 'IndependentEndpointAudit.lean')]:
        outputs.append(run(name, ['lake', 'env', 'lean', '-DwarningAsError=true',
                                  filename], formal))
    axioms = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",
                                  '\n'.join(outputs)):
        axioms[name] = {value.strip() for value in values.split(',') if value.strip()}
    required = {'Erdos506.Audit.n12_circleCount_ge_fifty_one',
                'IndependentN12.numCircles_pointSet_eq_circleCount',
                'IndependentN12.euclidean_lower_bound',
                'Erdos506.Audit.n12_restored_kappa_nonnegative',
                'Erdos506.erdos_506',
                'Erdos506.numCircles_pointSet_eq_circleCount',
                'Erdos506.V1.circleCount_ge_v1Target',
                'Erdos506.V1.exists_v1_extremizer',
                'Independent506Audit.exact_all',
                'Independent506Audit.exact_from_eight',
                'Independent506Audit.n14_euclidean_lower'}
    if not required <= axioms.keys():
        raise RuntimeError('One or more required endpoint axiom reports are missing')
    if any(values - STANDARD_AXIOMS for values in axioms.values()):
        raise RuntimeError('A transitive axiom list contains a nonstandard axiom')
    record['axioms'] = {name: sorted(values) for name, values in axioms.items()}
    if args.fresh:
        run('fresh-kernel-replay', ['lake', 'env', 'leanchecker', '--fresh',
                                    'Erdos506.Canonical'], formal)
    record['status'] = 'completed'
    record['success_marker'] = SUCCESS_MARKER
    save()
    print('Completed. Evidence:', logs)
    print(SUCCESS_MARKER, flush=True)


if __name__ == '__main__':
    main()
