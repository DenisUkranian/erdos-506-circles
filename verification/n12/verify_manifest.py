#!/usr/bin/env python3
"""Check every listed static package file; generated run logs are not premises."""
from pathlib import Path, PurePosixPath
import hashlib

R = Path(__file__).resolve().parent


def verify():
    seen = set()
    for line in (R / 'MANIFEST.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        relative = PurePosixPath(name)
        if relative.is_absolute() or '..' in relative.parts or name in seen:
            raise RuntimeError('Invalid or duplicate manifest path: ' + name)
        seen.add(name)
        if hashlib.sha256((R / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError('Manifest mismatch: ' + name)
    if not seen:
        raise RuntimeError('Empty package manifest')
    print(f'N12_MANIFEST=PASSED files={len(seen)}')
    return len(seen)


if __name__ == '__main__':
    verify()
