#!/usr/bin/env python3
"""Rebuild Erdos506.zip from the immutable v1.0.2 archive and reviewed sources.

All existing archive roots and file names are retained. Historical manifests
are left intact; only the active manifests are regenerated. No network, solver,
or precompiled executable is used by this packaging step.
"""
from __future__ import annotations

if not __debug__:
    raise SystemExit('Run without Python -O: packaging integrity checks are required.')

import argparse
import hashlib
from io import BytesIO
from pathlib import Path, PurePosixPath
import stat
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

SOURCE_SHA256 = '100316dcf37b1f424cf93df9e36ab539a3e97c3fdb05c87d641fd181bffd6298'
FIXED_TIME = (2026, 11, 30, 0, 0, 0)
REPO = Path(__file__).resolve().parents[1]
BASE_ROOT = 'Erdos506_MASTER_BY_N_2026-08-20_v57_RECOVERY_CHECKPOINT'
OUTER_ROOT = 'Erdos506'
N12_ROOT = 'Erdos506_n12'

# Entries map a ZIP member name to its bytes and its regular-file permission.
def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def read_zip(data: bytes) -> dict[str, tuple[bytes, int]]:
    entries = {}
    with ZipFile(BytesIO(data)) as archive:
        assert archive.testzip() is None, 'damaged ZIP'
        names = archive.namelist()
        assert len(names) == len(set(names)), 'duplicate ZIP entry'
        for info in archive.infolist():
            path = PurePosixPath(info.filename)
            assert not path.is_absolute() and '..' not in path.parts, info.filename
            mode = (info.external_attr >> 16) & 0xffff
            assert not stat.S_ISLNK(mode), info.filename
            if not info.is_dir():
                entries[info.filename] = (archive.read(info), (mode & 0o777) or 0o644)
    return entries

def make_zip(entries: dict[str, tuple[bytes, int]]) -> bytes:
    stream = BytesIO()
    with ZipFile(stream, 'w', compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for name, (data, mode) in sorted(entries.items()):
            info = ZipInfo(name, FIXED_TIME)
            info.compress_type = ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = ((stat.S_IFREG | mode) & 0xffff) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    return stream.getvalue()

def refresh_manifest(entries, name, additions=()):
    parent = str(PurePosixPath(name).parent)
    lines = entries[name][0].decode('utf-8').splitlines()
    paths = []
    for line in lines:
        if not line.strip():
            continue
        old_hash, path = line.split(None, 1)
        assert len(old_hash) == 64 and all(c in '0123456789abcdef' for c in old_hash)
        paths.append(path.strip().lstrip('*'))
    paths.extend(additions)
    assert len(paths) == len(set(paths)), name
    result = []
    for path in sorted(paths):
        member = str(PurePosixPath(parent) / path)
        assert member in entries, (name, path)
        result.append(digest(entries[member][0]) + '  ' + path)
    entries[name] = (('\n'.join(result) + '\n').encode(), 0o644)

def replace_from_directory(entries, root, directory):
    added = []
    if not directory.is_dir():
        raise FileNotFoundError(directory)
    for path in sorted(directory.rglob('*')):
        if not path.is_file():
            continue
        assert not path.is_symlink(), path
        relative = path.relative_to(directory).as_posix()
        assert '__pycache__' not in path.parts and not relative.endswith('.pyc'), path
        member = root + '/' + relative
        if member not in entries:
            added.append('./' + relative)
        entries[member] = (path.read_bytes(), 0o755 if path.suffix == '.sh' else 0o644)
    return added

def n12_entries(directory):
    # The manifest is also the exact source-package allowlist. This prevents a
    # developer's local binaries or Python cache from entering a release.
    manifest = directory / 'MANIFEST.sha256'
    names = []
    for line in manifest.read_text().splitlines():
        expected, name = line.split(None, 1)
        name = name.strip().lstrip('*')
        path = PurePosixPath(name)
        assert not path.is_absolute() and '..' not in path.parts, name
        source = directory / name
        assert source.is_file() and not source.is_symlink(), source
        assert digest(source.read_bytes()) == expected, source
        names.append(name)
    assert len(names) == len(set(names))
    names.append('MANIFEST.sha256')
    result = {}
    for name in names:
        source = directory / name
        member = str(PurePosixPath(N12_ROOT) / name)
        assert member not in result
        result[member] = (source.read_bytes(), 0o755 if source.suffix == '.sh' else 0o644)
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', required=True, type=Path, help='unaltered v1.0.2 Erdos506.zip')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--n12-dir', type=Path, default=REPO/'verification/n12')
    parser.add_argument('--base-overrides', type=Path, default=REPO/'verification/base-overrides')
    parser.add_argument('--outer-overrides', type=Path, default=REPO/'verification/archive-overrides')
    args = parser.parse_args()
    original = args.source.read_bytes()
    if digest(original) != SOURCE_SHA256:
        raise SystemExit('source archive does not match the immutable v1.0.2 SHA-256')
    outer = read_zip(original)
    base_name = OUTER_ROOT + '/packages/base.zip'
    base = read_zip(outer[base_name][0])
    additions = replace_from_directory(base, BASE_ROOT, args.base_overrides)
    n14_prefix='./n=14/01_COMPLETE_WORKING_PACKAGE/'
    n14_additions=['./'+p[len(n14_prefix):] for p in additions if p.startswith(n14_prefix)]
    refresh_manifest(base, BASE_ROOT+'/n=14/01_COMPLETE_WORKING_PACKAGE/MANIFEST.sha256', n14_additions)
    refresh_manifest(base, BASE_ROOT+'/MANIFEST_V57.sha256', additions)
    outer[base_name] = (make_zip(base), 0o644)
    outer[OUTER_ROOT+'/packages/n12.zip'] = (make_zip(n12_entries(args.n12_dir)), 0o644)
    additions = replace_from_directory(outer, OUTER_ROOT, args.outer_overrides)
    outer[OUTER_ROOT+'/VERSION.txt'] = (b'v1.0.3\n', 0o644)
    refresh_manifest(outer, OUTER_ROOT+'/PACKAGE_HASHES.sha256')
    refresh_manifest(outer, OUTER_ROOT+'/MANIFEST.sha256', additions)
    archive = make_zip(outer)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(archive)
    sidecar = args.output.with_name(args.output.name+'.sha256')
    sidecar.write_text(digest(archive)+'  '+args.output.name+'\n')
    print(f'{digest(archive)}  {args.output.name}')
    print('ERDOS506_V103_ARCHIVE_BUILD=PASSED')

if __name__ == '__main__':
    main()
