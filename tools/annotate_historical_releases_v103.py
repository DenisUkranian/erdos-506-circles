#!/usr/bin/env python3
"""Add a correction notice without changing historical release titles or assets."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

repo = os.environ['GITHUB_REPOSITORY']
notice = '''> **Correction — 30 November 2026:** This historical release contains substantive defects in the twelve-point proof and fourteen-point computational certificate. See [ERRATA.md](https://github.com/DenisUkranian/erdos-506-circles/blob/main/ERRATA.md) and the corrected [v1.0.3 release](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3). The numerical values remain unchanged. The original tag, title, asset names, and asset bytes below are preserved for traceability.\n\n'''
for tag in ('v1.0.0', 'v1.0.2'):
    result = subprocess.run(['gh','api',f'repos/{repo}/releases/tags/{tag}'],check=True,text=True,capture_output=True)
    before = json.loads(result.stdout)
    body = before.get('body') or ''
    if body.startswith(notice):
        continue
    payload = {'body': notice + body}
    with tempfile.TemporaryDirectory(prefix='erdos506-release-notice-') as temp:
        path = Path(temp)/'payload.json'
        path.write_text(json.dumps(payload))
        subprocess.run(['gh','api','--method','PATCH',f'repos/{repo}/releases/{before["id"]}','--input',str(path)],check=True,stdout=subprocess.DEVNULL)
    after = json.loads(subprocess.run(['gh','api',f'repos/{repo}/releases/tags/{tag}'],check=True,text=True,capture_output=True).stdout)
    keys = ('tag_name','target_commitish','name')
    if any(before[k] != after[k] for k in keys):
        raise SystemExit(f'Historical metadata unexpectedly changed: {tag}')
    expected = sorted((x['id'],x['name'],x['digest'],x['size']) for x in before['assets'])
    actual = sorted((x['id'],x['name'],x['digest'],x['size']) for x in after['assets'])
    if expected != actual:
        raise SystemExit(f'Historical assets unexpectedly changed: {tag}')
    print(f'{tag}: correction notice added; title and assets preserved')
