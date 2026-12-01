#!/usr/bin/env python3
"""Prepare, execute and package a fresh GitHub Actions n=10 replay."""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
RUNNER = HERE / 'run_n10_certified.py'
ARCHIVE_URL = 'https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip'
ARCHIVE_SHA = '851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd'
PINS = {
 'generate_erdos506_n10_max5_circle_cnf.py': 'd79345f50626befa9d491e60ccb25c281891846151c12859669946dfa4992ec2',
 'verify_erdos506_n10_max5_circle_AA_exact.py': '1fa2e528a88e65088118ff9a1e171ddd1543e55bf431c2ab797313bc4ee59604',
 'verify_erdos506_n10_max5_circle_AB_exact.py': '7ef4a631a11a1bcab406c56919456ba2290cf6d4e18ad2b57bcd2436a9714c43'}
TOOLS = {
 'cadical': ('https://github.com/arminbiere/cadical.git', 'f13d74439a5b5c963ac5b02d05ce93a8098018b8'),
 'drat': ('https://github.com/marijnheule/drat-trim.git', '2e3b2dc0ecf938addbd779d42877b6ed69d9a985'),
 'cake': ('https://github.com/tanyongkiam/cake_lpr.git', '033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2')}
CAKE_FILES = {
 'Makefile': '5e001c7eafc88afc562f05aea80cbc86bad45a3335a0b57024dbe7c53beb5342',
 'basis_ffi.c': 'bd498883fdc0577d734a771fe8197c5ff571f2abdd769b8dc95d46818db5cbbc',
 'cake_lpr.S': 'd20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7',
 'cake_lpr_arm8.S': '50b63e18facbf1e6a814ab4bd5c9c9175d59ba3eb271286ffaabff5499c4852b'}
GIANTS = ['AB_n5_2_types_7_5_1', 'AB_n5_2_types_8_3_2', 'AB_n5_3_b4_16_l4_0_L_13']
GROUPS = 12

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()

def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')

def checked(command, cwd, log):
    command = list(map(str, command))
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open('wb') as f:
        r = subprocess.run(command, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
    if r.returncode != 0:
        print('FAILED_COMMAND_OUTPUT_BEGIN\n' + log.read_text(errors='replace')[-24000:]
              + '\nFAILED_COMMAND_OUTPUT_END', flush=True)
    require(r.returncode == 0, 'Command failed: ' + repr(command) + '; see ' + str(log))
    return {'command': command, 'returncode': r.returncode, 'log': str(log), 'log_sha256': digest(log)}

def inventory(package):
    for name, expected in PINS.items():
        require(digest(package / name) == expected, 'Canonical source changed: ' + name)
    cases = []
    for branch in ('AA', 'AB'):
        path = package / ('verify_erdos506_n10_max5_circle_' + branch + '_exact.py')
        spec = importlib.util.spec_from_file_location('schedule_' + branch, path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        listing = module.exhaustive_cases()
        require(len(listing) == 61 and len({n for n, _ in listing}) == 61, 'Bad canonical inventory')
        cases.extend({'id': branch + '_' + name, 'branch': branch, 'name': name, 'extra': list(map(str, extra))}
                     for name, extra in listing)
    require(len(cases) == 122 and len({c['id'] for c in cases}) == 122, 'Bad full inventory')
    return cases

def safe_member(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and '..' not in path.parts, 'Unsafe archive path')

def aggregate_smoke(bundle, cases, smoke, command):
    """Exercise the actual aggregate case/log contracts before expensive jobs."""
    spec = importlib.util.spec_from_file_location('smoke_aggregator', HERE / 'merge_n10_ci.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    case = next(c for c in cases if c['id'] == 'AA_n5_1_b4_24')
    group = case['group']
    entries = [{'path': str(p.relative_to(smoke)), 'bytes': p.stat().st_size, 'sha256': digest(p)}
               for p in sorted(smoke.rglob('*')) if p.is_file()]
    index = {'schema': 'erdos506-n10-ci-package-v1', 'group': group, 'files': entries, 'excluded': []}
    checkdir = bundle / 'aggregate-smoke'
    checkdir.mkdir()
    packed = checkdir / 'real-case.zip'
    prefix = 'group-%02d/' % group
    with zipfile.ZipFile(packed, 'w', compression=zipfile.ZIP_DEFLATED) as z:
        for row in entries:
            z.write(smoke / row['path'], prefix + row['path'])
        z.writestr(prefix + 'PACKAGE_INDEX.json', json.dumps(index))
        # The parent runner's actual stdout is part of its invocation receipt.
        run_stdout = (bundle / 'build-logs/canonical-smoke.log').read_bytes()
        z.writestr(prefix + 'RUN_STDOUT.log', run_stdout)
    # Add the actual parent stdout to the index before reading the ZIP.
    stdout_row = {'path': 'RUN_STDOUT.log', 'bytes': len(run_stdout),
                  'sha256': hashlib.sha256(run_stdout).hexdigest()}
    index['files'].append(stdout_row)
    rebuilt = checkdir / 'real-case-indexed.zip'
    with zipfile.ZipFile(packed) as original, zipfile.ZipFile(rebuilt,'w',compression=zipfile.ZIP_DEFLATED) as z:
        for name in original.namelist():
            z.writestr(name, json.dumps(index).encode() if name.endswith('/PACKAGE_INDEX.json') else original.read(name))
    packed.unlink()
    state = json.loads((smoke / 'status.json').read_text())
    invocation = {'status': 'PASSED', 'returncode': 0, 'command': list(map(str, command)),
                  'expected_cases': [case['id']]}
    with zipfile.ZipFile(rebuilt) as z:
        package = module.Package(z, rebuilt)
        result = module.validate_group(package, {'binary_sha256': {k: digest(bundle / 'tools' / k) for k in ('cadical','drat_trim','lrat_check')}}, [case], invocation)
    require(len(result) == 1 and result[0]['id'] == case['id'], 'Aggregate component smoke failed')
    write_json(checkdir / 'result.json', {'status': 'PASSED', 'canonical_cases': 1,
        'case': case['id'], 'scope': 'Real positive per-group aggregate-contract control; not a complete 122-case replay.',
        'aggregator_source_sha256': digest(HERE / 'merge_n10_ci.py'),
        'package_sha256': digest(rebuilt), 'package_bytes': rebuilt.stat().st_size})

def prepare(root):
    root.mkdir(parents=True, exist_ok=False)
    bundle = root / 'bundle'
    bundle.mkdir()
    logs = bundle / 'build-logs'
    logs.mkdir()
    archive = root / 'Erdos506.zip'
    urllib.request.urlretrieve(ARCHIVE_URL, archive)
    require(digest(archive) == ARCHIVE_SHA, 'Release archive SHA mismatch')
    unpacked = root / 'release'
    with zipfile.ZipFile(archive) as z:
        for member in z.infolist():
            safe_member(member.filename)
        z.extractall(unpacked)
    outer = unpacked / 'Erdos506'
    base_zip = outer / 'packages/base.zip'
    require(base_zip.is_file(), 'The authenticated outer release has no nested base.zip')
    hashes = {}
    for line in (outer / 'PACKAGE_HASHES.sha256').read_text().splitlines():
        expected, name = line.split(None, 1)
        hashes[name.strip().lstrip('*')] = expected
    base_hash = digest(base_zip)
    require(hashes.get('packages/base.zip') == base_hash, 'Nested base archive checksum mismatch')
    base_dir = root / 'base'
    with zipfile.ZipFile(base_zip) as z:
        require(len(z.namelist()) == len(set(z.namelist())), 'Duplicate nested ZIP member')
        for member in z.infolist():
            safe_member(member.filename)
        z.extractall(base_dir)
    found = [p.parent for p in base_dir.rglob('generate_erdos506_n10_max5_circle_cnf.py')
             if p.parent.name == '01_COMPLETE_WORKING_PACKAGE' and p.parent.parent.name == 'n=10']
    require(len(found) == 1, 'Canonical package is not uniquely located in the nested base archive')
    write_json(logs / 'package-extraction.json', {'status': 'PASSED',
        'archive_sha256': ARCHIVE_SHA, 'nested_base_sha256': base_hash,
        'canonical_package': str(found[0])})
    dispatcher = found[0] / 'run_independent_proof.sh'
    if dispatcher.is_file():
        print('N10_REFERENCE_DISPATCHER_BEGIN\n' + dispatcher.read_text()[:30000]
              + '\nN10_REFERENCE_DISPATCHER_END', flush=True)
    package = bundle / 'package'
    shutil.copytree(found[0], package)
    cases = inventory(package)
    sizes = [0] * GROUPS
    by_id = {c['id']: c for c in cases}
    require(set(GIANTS) <= set(by_id), 'Known large cases missing')
    for group, name in enumerate(GIANTS):
        by_id[name]['group'] = group
        sizes[group] += 1
    for case in cases:
        if 'group' not in case:
            group = min(range(GROUPS), key=lambda i: (sizes[i], i))
            case['group'] = group
            sizes[group] += 1
    cases = [by_id[n] for n in GIANTS] + [c for c in cases if c['id'] not in GIANTS]
    require(sum(sizes) == 122 and max(sizes) <= 11, 'Invalid partition')
    commands = []
    for name, (url, commit) in TOOLS.items():
        dest = root / ('source-' + name)
        commands.append(checked(['git', 'clone', '--no-checkout', '--filter=blob:none', url, dest],
                                root, logs / (name + '-clone.log')))
        commands.append(checked(['git', '-C', dest, 'checkout', '--detach', commit],
                                root, logs / (name + '-checkout.log')))
        actual = subprocess.check_output(['git', '-C', dest, 'rev-parse', 'HEAD'], text=True).strip()
        require(actual == commit, 'Tool revision mismatch')
    cadical, drat, cake = (root / ('source-' + n) for n in ('cadical', 'drat', 'cake'))
    commands.append(checked(['./configure'], cadical, logs / 'cadical-configure.log'))
    commands.append(checked(['make', '-j2'], cadical, logs / 'cadical-build.log'))
    commands.append(checked(['gcc', '-D_DEFAULT_SOURCE', '-std=c99', '-O2', 'drat-trim.c', '-o', 'drat-trim'],
                            drat, logs / 'drat-build.log'))
    commands.append(checked(['gcc', '-D_DEFAULT_SOURCE', '-DLONGTYPE', '-std=c99', '-O2', 'lrat-check.c', '-o', 'lrat-check'],
                            drat, logs / 'legacy-checker-build.log'))
    for name, expected in CAKE_FILES.items():
        require(digest(cake / name) == expected, 'Released CakeML source checksum mismatch: ' + name)
    commands.append(checked(['sha256sum', '-c', 'cake_lpr.sha256'], cake, logs / 'cake-checksums.log'))
    commands.append(checked(['make'], cake, logs / 'cake-build.log'))
    tools_dir = bundle / 'tools'
    tools_dir.mkdir()
    binaries = {'cadical': cadical / 'build/cadical', 'drat_trim': drat / 'drat-trim',
                'lrat_check': cake / 'cake_lpr', 'legacy_lrat_check': drat / 'lrat-check'}
    for key, path in binaries.items():
        shutil.copy2(path, tools_dir / key)
    generator = package / 'generate_erdos506_n10_max5_circle_cnf.py'
    with tempfile.TemporaryDirectory(dir=root, prefix='canonical-inputs-') as temp:
        cnf = Path(temp) / 'instance.cnf'
        for case in cases:
            checked([sys.executable, '-I', '-B', generator, cnf, '--ordinary-pair', case['branch'], *case['extra']],
                    package, logs / ('generate-' + case['id'] + '.log'))
            case.update(cnf_sha256=digest(cnf), cnf_bytes=cnf.stat().st_size)
    require(inventory(package), 'Post-generation source check failed')
    base_args = [sys.executable, '-I', '-B', RUNNER, '--package', package,
                 '--cadical', tools_dir / 'cadical', '--drat-trim', tools_dir / 'drat_trim',
                 '--case', 'AA_n5_1_b4_24', '--seed', '1', '--trim-first', '--jobs', '1']
    legacy_out = bundle / 'legacy-rejection-control'
    legacy_cmd = base_args + ['--lrat-check', tools_dir / 'legacy_lrat_check', '--output', legacy_out]
    with (logs / 'legacy-runner-rejection.log').open('wb') as f:
        old = subprocess.run(list(map(str, legacy_cmd)), stdout=f, stderr=subprocess.STDOUT)
    old_state = json.loads((legacy_out / 'status.json').read_text())
    require(old.returncode != 0 and old_state['status'] == 'FAILED' and not old_state['cases']
            and old_state.get('error') == 'tool control failed: lrat_valid',
            'Public runner did not reject the legacy LRAT checker before canonical work')
    smoke = bundle / 'canonical-smoke'
    smoke_cmd = base_args + ['--lrat-check', tools_dir / 'lrat_check', '--output', smoke,
                            '--cake-heap-mib', '1024', '--cake-stack-mib', '128']
    commands.append(checked(smoke_cmd, package, logs / 'canonical-smoke.log'))
    smoke_state = json.loads((smoke / 'status.json').read_text())
    require(smoke_state['status'] == 'PASSED' and smoke_state['passed_cases'] == 1,
            'Real canonical smoke did not pass')
    aggregate_smoke(bundle, cases, smoke, smoke_cmd)
    # The smoke is an extra control, not a replacement for its fresh group run.
    smoke_omitted = []
    for p in list(smoke.rglob('*.gz')) + [q for q in smoke.rglob('*.cnf') if q.stat().st_size > 4096]:
        smoke_omitted.append({'path': str(p.relative_to(bundle)), 'sha256': digest(p), 'bytes': p.stat().st_size})
        p.unlink()
    manifest = {
      'schema': 'erdos506-n10-ci-plan-v1', 'created_utc': now(),
      'source_commit': os.environ['GITHUB_SHA'], 'run_id': os.environ['GITHUB_RUN_ID'],
      'prepare_run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
      'archive_sha256': ARCHIVE_SHA, 'archive_url': ARCHIVE_URL, 'nested_base_sha256': base_hash,
      'canonical_source_sha256': PINS, 'groups': GROUPS, 'cases': cases,
      'runner_source_sha256': digest(RUNNER), 'ci_source_sha256': digest(Path(__file__)),
      'binary_sha256': {key: digest(tools_dir / key) for key in ('cadical','drat_trim','lrat_check')},
      'tool_sources': {key: {'repository': url, 'commit': commit} for key, (url,commit) in TOOLS.items()},
      'cake_released_sources_sha256': CAKE_FILES,
      'compiler': subprocess.check_output(['gcc','--version'], text=True).splitlines()[0],
      'python': sys.version, 'build_commands': commands,
      'preflight': {'legacy_rejected_before_cases': True, 'fresh_canonical_smoke': 'AA_n5_1_b4_24',
                    'omitted_smoke_artifacts': smoke_omitted},
      'formal_boundary': 'Released CakeML assembly checksum-checked and assembled; full HOL4/CakeML development not rebuilt.'}
    write_json(bundle / 'manifest.json', manifest)
    checksums = {str(p.relative_to(bundle)): {'sha256': digest(p), 'bytes': p.stat().st_size}
                 for p in sorted(bundle.rglob('*')) if p.is_file()}
    write_json(bundle / 'BUNDLE_INDEX.json', checksums)
    dist = root / 'dist'
    dist.mkdir()
    packed = dist / 'n10-tools.tar.gz'
    with tarfile.open(packed, 'w:gz') as tar:
        tar.add(bundle, arcname='bundle')
    bundle_hash = digest(packed)
    (dist / 'n10-tools.tar.gz.sha256').write_text(bundle_hash + '  n10-tools.tar.gz\n')
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        f.write('bundle_sha256=' + bundle_hash + '\n')
        f.write('bundle_artifact_name=n10-tools-' + os.environ['GITHUB_RUN_ID'] + '-' + os.environ['GITHUB_RUN_ATTEMPT'] + '\n')
        f.write('matrix=' + json.dumps({'group': list(range(GROUPS))}, separators=(',',':')) + '\n')
    print('N10_CI_PREPARE=PASSED cases=122 groups=12 bundle_sha256=' + bundle_hash, flush=True)

def unpack(root, download, expected):
    root.mkdir(parents=True, exist_ok=False)
    tarpath = download / 'n10-tools.tar.gz'
    require(digest(tarpath) == expected, 'Same-run tool bundle SHA mismatch')
    with tarfile.open(tarpath, 'r:gz') as tar:
        for info in tar.getmembers():
            safe_member(info.name)
            require(info.isdir() or info.isfile(), 'Non-regular bundle member')
        tar.extractall(root, filter='data')
    bundle = root / 'bundle'
    index = json.loads((bundle / 'BUNDLE_INDEX.json').read_text())
    actual = {str(p.relative_to(bundle)) for p in bundle.rglob('*') if p.is_file()
              and p != bundle / 'BUNDLE_INDEX.json'}
    require(actual == set(index), 'Bundle file inventory mismatch')
    for name, spec in index.items():
        p = bundle / name
        require(digest(p) == spec['sha256'] and p.stat().st_size == spec['bytes'], 'Bad bundle file: ' + name)
    manifest = json.loads((bundle / 'manifest.json').read_text())
    require(manifest['source_commit'] == os.environ['GITHUB_SHA'], 'Cross-commit bundle')
    require(manifest['run_id'] == os.environ['GITHUB_RUN_ID'], 'Cross-run bundle')
    require(manifest['runner_source_sha256'] == digest(RUNNER), 'Runner differs from prepare')
    require(manifest['ci_source_sha256'] == digest(Path(__file__)), 'CI driver differs from prepare')
    actual_cases = {c['id']: c for c in inventory(bundle / 'package')}
    require(set(actual_cases) == {c['id'] for c in manifest['cases']}, 'Bad case plan')
    for case in manifest['cases']:
        for key in ('branch','name','extra'):
            require(case[key] == actual_cases[case['id']][key], 'Changed case arguments')
    return bundle, manifest

def run_group(root, download, expected, group):
    bundle, manifest = unpack(root, download, expected)
    require(0 <= group < GROUPS, 'Unknown group')
    cases = [c['id'] for c in manifest['cases'] if c['group'] == group]
    require(10 <= len(cases) <= 11, 'Wrong group size')
    output = root / ('group-%02d' % group)
    command = [sys.executable, '-I', '-B', RUNNER, '--package', bundle / 'package',
               '--cadical', bundle / 'tools/cadical', '--drat-trim', bundle / 'tools/drat_trim',
               '--lrat-check', bundle / 'tools/lrat_check', '--output', output,
               '--jobs', '1', '--seed', '1', '--trim-first',
               '--cake-heap-mib', '1024', '--cake-stack-mib', '128']
    for case in cases:
        command += ['--case', case]
    command = list(map(str, command))
    invocation = {'status': 'RUNNING', 'command': command, 'started_utc': now(),
                  'group': group, 'expected_cases': cases, 'bundle_sha256': expected,
                  'source_commit': os.environ['GITHUB_SHA'], 'run_id': os.environ['GITHUB_RUN_ID'],
                  'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
                  'runner_source_sha256': digest(RUNNER)}
    path = root / ('launch-%02d.json' % group)
    write_json(path, invocation)
    with (root / ('run-%02d.log' % group)).open('wb') as f:
        result = subprocess.run(command, stdout=f, stderr=subprocess.STDOUT)
    invocation.update(status='PASSED' if result.returncode == 0 else 'FAILED',
                      returncode=result.returncode, finished_utc=now())
    write_json(path, invocation)
    print('N10_CI_GROUP=' + invocation['status'] + ' group=' + str(group), flush=True)
    return result.returncode

def pack_group(root, destination, group):
    out = root / ('group-%02d' % group)
    require(out.is_dir(), 'No group output to package')
    launch = root / ('launch-%02d.json' % group)
    log = root / ('run-%02d.log' % group)
    if launch.exists(): shutil.copy2(launch, out / 'RUN_INVOCATION.json')
    if log.exists(): shutil.copy2(log, out / 'RUN_STDOUT.log')
    kept, excluded = [], []
    files = []
    sample_ids = {'AA_n5_1_b4_24', 'AB_n5_1_b4_24'}
    for p in sorted(out.rglob('*')):
        if not p.is_file() or p.is_symlink():
            continue
        rel = str(p.relative_to(out))
        if rel == 'PACKAGE_INDEX.json':
            continue
        row = {'path': rel, 'bytes': p.stat().st_size, 'sha256': digest(p)}
        small_fixture = p.suffix in {'.drat','.lrat'} and p.stat().st_size <= 4096
        sample = p.name == 'proof.lrat.gz' and p.parent.name in sample_ids and p.stat().st_size <= 2 * (1 << 20)
        if p.suffix in {'.json','.log','.cnf'} or small_fixture or sample:
            kept.append(row)
            files.append(p)
        else:
            excluded.append(row)
    index = {'schema':'erdos506-n10-ci-package-v1','group':group,'files':kept,'excluded':excluded,
             'scope':'All JSON, logs and canonical CNFs; bounded small proof samples. Large proof traces are not distributed.'}
    write_json(out / 'PACKAGE_INDEX.json', index)
    destination.mkdir(parents=True, exist_ok=True)
    packed = destination / ('group-%02d.zip' % group)
    with zipfile.ZipFile(packed, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        for p in files + [out / 'PACKAGE_INDEX.json']:
            z.write(p, arcname=out.name + '/' + str(p.relative_to(out)))
    (destination / (packed.name + '.sha256')).write_text(digest(packed) + '  ' + packed.name + '\n')
    print('N10_CI_PACKAGE group=' + str(group) + ' bytes=' + str(packed.stat().st_size), flush=True)

def main():
    require(not sys.flags.optimize, 'Run without Python optimization')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['prepare','run','pack','unpack'])
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--download', type=Path)
    parser.add_argument('--bundle-sha256')
    parser.add_argument('--group', type=int)
    parser.add_argument('--destination', type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.mode == 'prepare':
        prepare(root)
        return 0
    if args.mode == 'pack':
        pack_group(root, args.destination.resolve(), args.group)
        return 0
    require(args.download is not None and args.bundle_sha256 is not None, 'Missing bundle arguments')
    if args.mode == 'unpack':
        unpack(root, args.download.resolve(), args.bundle_sha256)
        return 0
    return run_group(root, args.download.resolve(), args.bundle_sha256, args.group)

if __name__ == '__main__':
    raise SystemExit(main())
