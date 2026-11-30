#!/usr/bin/env python3
from __future__ import annotations
import json, os, re, stat, subprocess, sys, tempfile, zipfile
from pathlib import Path
if not __debug__:
 raise SystemExit('Verification requires Python assertions; do not use -O or PYTHONOPTIMIZE.')
R=Path(__file__).resolve().parent

def safe_zip(p):
 with zipfile.ZipFile(p) as z:
  ns=z.namelist(); assert len(ns)==len(set(ns)),p
  assert z.testzip() is None,p
  for i in z.infolist():
   q=Path(i.filename); assert not q.is_absolute() and '..' not in q.parts,(p,i.filename)
   mode=(i.external_attr>>16)&0xffff; assert not stat.S_ISLNK(mode),(p,i.filename)

def root_of(d):
 xs=[p for p in d.iterdir() if p.is_dir()]; assert len(xs)==1,xs; return xs[0]

# This historical filename remains a compatibility entry point. The same
# vendoring and package-structure checks also apply to the corrected v1.0.3.
assert (R/'VERSION.txt').read_text().strip() in {'v1.0.2','v1.0.3'}
for p in [R/'packages/base.zip',R/'packages/n12.zip',*sorted((R/'packages/n13').glob('*.zip'))]: safe_zip(p)
with tempfile.TemporaryDirectory(prefix='erdos506_v102_') as td:
 td=Path(td); d=td/'base'; d.mkdir()
 with zipfile.ZipFile(R/'packages/base.zip') as z:z.extractall(d)
 b=root_of(d); n10=b/'n=10/01_COMPLETE_WORKING_PACKAGE'; n14=b/'n=14/01_COMPLETE_WORKING_PACKAGE'
 vendor=b/'third_party/python'; assert vendor.is_dir(),vendor
 subprocess.run(['sha256sum','-c','MANIFEST.sha256'],cwd=vendor,check=True,stdout=subprocess.DEVNULL)
 env=os.environ.copy(); env['PYTHONPATH']=str(vendor); env['PYTHONNOUSERSITE']='1'; env['PYTHONDONTWRITEBYTECODE']='1'
 subprocess.run([sys.executable,'-B','-S','-c',"import sympy,mpmath; assert sympy.__version__=='1.14.0'; assert mpmath.__version__=='1.3.0'"],env=env,check=True)
 subprocess.run(['sha256sum','-c','SAT_VENDOR_MANIFEST.sha256'],cwd=n10,check=True,stdout=subprocess.DEVNULL)
 pkg=json.loads((n10/'sat_env/node_modules/cadical-wasm/package.json').read_text())
 assert pkg['name']=='cadical-wasm' and pkg['version']=='0.1.2'
 r10=(n10/'run_independent_proof.sh').read_text(); assert 'sha256sum -c SAT_VENDOR_MANIFEST.sha256' in r10
 r14=(n14/'run_extended_final_n14.sh').read_text()
 assert 'crosscheck_erdos506_n14_102700_all_286.py /tmp/e506_102700_all 60' in r14
 for p in b.rglob('*.sh'): subprocess.run(['bash','-n',str(p)],check=True)
 for p in [n10/'run_independent_proof.sh',n10/'run_dependency_free_core.sh',n14/'run_extended_final_n14.sh']:
  t=p.read_text(errors='replace')
  assert not re.search(r'(^|[;&|]\s*)(curl|wget|npm\s+install|pip\s+install)',t,re.M),p
print('ERDOS506_V102_AUDIT=PASSED')
