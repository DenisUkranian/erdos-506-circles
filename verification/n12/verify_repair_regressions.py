#!/usr/bin/env python3
"""Check that the two repaired failure modes cannot silently re-enter the proof path."""
from pathlib import Path
import importlib.util
import json
import subprocess
import tempfile

R = Path(__file__).resolve().parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


results = {}
terminal = load('restored_repair_regression', R / 'verify_restored_melchior.py')
with tempfile.TemporaryDirectory(prefix='erdos506-n12-regression-') as temporary:
    root = Path(temporary)
    local = root / 'local'
    local.mkdir()
    original = (R / 'local/n12_allowed96.tsv').read_text().splitlines()
    reduced = [line for line in original if tuple(map(int, line.split())) != (7, 8, 4, 0)]
    (local / 'n12_allowed96.tsv').write_text('\n'.join(reduced) + '\n')
    terminal.R = root
    try:
        terminal.verify()
    except ValueError as error:
        results['omitted_simplicial_row_rejected'] = str(error)
    else:
        raise RuntimeError('A table missing the real simplicial row was accepted')
    legacy = [R / 'exact/B67/verify_n12_B67_k12_fixed.cpp',
              R / 'exact/B68/verify_n12_B68_r0_components.cpp',
              R / 'exact/B68/verify_n12_B68_r2_root.cpp']
    outputs = []
    for index, source in enumerate(legacy):
        binary = root / ('legacy_' + str(index))
        compiled = subprocess.run(['g++', '-O0', '-std=c++20', str(source), '-o', str(binary)],
                                  capture_output=True, text=True)
        if compiled.returncode:
            raise RuntimeError(compiled.stderr)
        completed = subprocess.run([str(binary)], capture_output=True, text=True, timeout=5)
        if completed.returncode != 64 or 'NONCERTIFYING_LEGACY_ENGINE' not in completed.stderr:
            raise RuntimeError(('Retired engine unexpectedly certified a result', str(source),
                                completed.returncode, completed.stdout, completed.stderr))
        if 'PASSED' in completed.stdout or 'ALL_R_NO' in completed.stdout:
            raise RuntimeError('Retired engine emitted an active proof-success marker')
        outputs.append({'source': str(source.relative_to(R)), 'returncode': completed.returncode,
                        'stderr': completed.stderr.strip()})
    results['retired_fixed_order_engines'] = outputs
print(json.dumps({'status': 'PASS', 'results': results}, indent=2))
