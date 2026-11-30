#!/usr/bin/env python3
from __future__ import annotations
import argparse, hashlib, os, shutil, subprocess, sys, tempfile, zipfile
from pathlib import Path
if not __debug__:
 raise SystemExit('Verification requires Python assertions; do not use -O or PYTHONOPTIMIZE.')
R=Path(__file__).resolve().parent
PACKAGES=[
 ('base',R/'packages/base.zip','MANIFEST_V57.sha256'),
 ('n12',R/'packages/n12.zip','MANIFEST.sha256'),
 ('B80',R/'packages/n13/B80.zip','MANIFEST.sha256'),
 ('B81',R/'packages/n13/B81.zip','MANIFEST.sha256'),
 ('B82',R/'packages/n13/B82.zip','MANIFEST.sha256'),
 ('B83',R/'packages/n13/B83.zip','MANIFEST.sha256'),
]
def sh(cmd,cwd=None,quiet=False):
 print('+',' '.join(map(str,cmd)),flush=True)
 q=subprocess.run(cmd,cwd=cwd,stdout=subprocess.DEVNULL if quiet else None,stderr=subprocess.STDOUT if quiet else None)
 if q.returncode: raise SystemExit(f'command failed rc={q.returncode}: {cmd}')
def verify_formal(lean_source,lean_work_dir=None,lean_fresh=False):
 if lean_source is None:
  raise SystemExit('Full verification requires --lean-source PATH (or ERDOS506_LEAN_SOURCE). The legacy n=14 computational certificate is withdrawn; see formal/README.md for the pinned independent Lean replacement.')
 lean_source=Path(lean_source).resolve()
 if not lean_source.is_dir(): raise SystemExit(f'missing prepared Lean source: {lean_source}')
 verifier=R/'formal/verify.py'
 if not verifier.is_file(): raise SystemExit(f'missing formal verifier: {verifier}')
 cmd=[sys.executable,'-B',str(verifier),'--source',str(lean_source)]
 if lean_work_dir is not None: cmd+=['--work-dir',str(Path(lean_work_dir).resolve())]
 if lean_fresh: cmd.append('--fresh')
 print('+',' '.join(cmd),flush=True)
 # Success must come from this process, not a retained transcript. The formal
 # verifier checks source pins, unchanged proof bodies, live builds and axioms.
 q=subprocess.run(cmd,cwd=R,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 print(q.stdout,end='')
 if q.returncode: raise SystemExit(f'formal verification failed rc={q.returncode}')
 if 'ERDOS506_FORMAL_REPLAY=PASSED' not in q.stdout.splitlines():
  raise SystemExit('formal verification did not emit the required live success marker')
def sha(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def root_of(d):
 xs=[p for p in d.iterdir() if p.is_dir()]
 if len(xs)!=1: raise SystemExit(f'expected one root in {d}, got {xs}')
 return xs[0]
def quick():
 if (R/'MANIFEST.sha256').exists():
  sh(['sha256sum','-c','MANIFEST.sha256'],cwd=R,quiet=True)
  print('TOP_MANIFEST=PASSED')
 expected={}
 for ln in (R/'PACKAGE_HASHES.sha256').read_text().splitlines():
  h,n=ln.split(None,1);expected[n.strip()]=h
 for name,p,manifest in PACKAGES:
  rel=str(p.relative_to(R)); got=sha(p); assert expected[rel]==got,(rel,expected[rel],got)
  with zipfile.ZipFile(p) as z:
   bad=z.testzip(); assert bad is None,(name,bad)
  print(f'PACKAGE={name} SHA256={got} ZIP=OK')
 with tempfile.TemporaryDirectory(prefix='erdos506_quick_') as td:
  td=Path(td)
  for name,p,manifest in PACKAGES:
   d=td/name;d.mkdir();
   with zipfile.ZipFile(p) as z:z.extractall(d)
   root=root_of(d); mf=root/manifest; assert mf.exists(),(name,mf)
   sh(['sha256sum','-c',mf.name],cwd=root,quiet=True)
   print(f'MANIFEST={name} PASSED')
   if name=='n12':
    sh([sys.executable,'verify_quick.py'],cwd=root)
 markers={
  R/'audits/base/recovery.log':'ERDOS506_V57_RECOVERY_CHECKPOINT_AUDIT=PASSED',
  R/'audits/base/n8.log':'EXACT CHECK PASSED',
  R/'audits/base/n9.log':'n=9 independent proof audit: PASSED',
  R/'audits/base/n10.log':'n=10 dependency-free persisted core: PASSED',
  R/'audits/base/n11.log':'PHASE 3 PASSED: B=56 impossible',
  R/'audits/base/n14.log':'N14_INDEPENDENT_FORMAL_AUDIT=PASSED',
  R/'audits/base/n15.log':'n=15 one-folder independent audit: PASSED',
  R/'audits/base/n16.log':'n=16 exact-arithmetic certificate: PASSED',
  R/'audits/base/n17.log':'all large-carrier arithmetic cells',
  R/'audits/n12.log':'ERDOS506_N12_COMPLETE=PASSED',
  R/'audits/n13/B80.log':'ERDOS506_N13_B80_V76=PASSED',
  R/'audits/n13/B81.log':'ERDOS506_N13_B81_V75=PASSED',
  R/'audits/n13/B82.log':'ERDOS506_N13_B82_V74=PASSED',
  R/'audits/n13/B83.log':'ERDOS506_N13_B83_COMPLETE=PASSED',
 }
 for p,m in markers.items():
  assert m in p.read_text(errors='replace'),(p,m)
 print('RETAINED_FINAL_AUDITS=PASSED')
 sh(['python3','verify_values.py'],cwd=R)
 print('ERDOS506_QUICK_AUDIT=PASSED')
def full(lean_source,lean_work_dir=None,lean_fresh=False):
 if lean_source is None:
  raise SystemExit('Full verification requires --lean-source PATH (or ERDOS506_LEAN_SOURCE). The legacy n=14 computational certificate is withdrawn; see formal/README.md for the pinned independent Lean replacement.')
 lean_source=Path(lean_source).resolve()
 if not lean_source.is_dir(): raise SystemExit(f'missing prepared Lean source: {lean_source}')
 quick()
 verify_formal(lean_source,lean_work_dir,lean_fresh)
 with tempfile.TemporaryDirectory(prefix='erdos506_full_') as td:
  td=Path(td);roots={}
  for name,p,_ in PACKAGES:
   d=td/name;d.mkdir()
   sh(['unzip','-q',str(p),'-d',str(d)])
   roots[name]=root_of(d)
  b=roots['base']
  python_vendor=b/'third_party/python'
  if not python_vendor.is_dir(): raise SystemExit('missing vendored Python CAS runtime')
  prior_pythonpath=os.environ.get('PYTHONPATH','')
  os.environ['PYTHONPATH']=str(python_vendor)+(os.pathsep+prior_pythonpath if prior_pythonpath else '')
  os.environ['PYTHONNOUSERSITE']='1'
  os.environ['PYTHONDONTWRITEBYTECODE']='1'
  sh([sys.executable,'-B','-S','-c',"import sympy,mpmath; assert sympy.__version__=='1.14.0'; assert mpmath.__version__=='1.3.0'; print('PYTHON_CAS_VENDOR=PASSED')"])
  sh(['bash','95_POST_V56_RECOVERY_CHECKPOINT/run_recovery_audit.sh'],cwd=b)
  sh(['python3','erdos506_f8_17_verify.py'],cwd=b/'n=8/01_COMPLETE_WORKING_PACKAGE')
  sh(['bash','run_independent_proof.sh'],cwd=b/'n=9/01_COMPLETE_WORKING_PACKAGE')
  sh(['bash','run_independent_proof.sh'],cwd=b/'n=10/01_COMPLETE_WORKING_PACKAGE')
  for s in ['run_phase_1_B48_B53.sh','run_phase_2_B54_B55.sh','run_phase_3_B56.sh']:
   sh(['bash',s],cwd=b/'n=11/01_COMPLETE_WORKING_PACKAGE')
  print('N14_PROOF=INDEPENDENT_LEAN_ENDPOINT; withdrawn legacy computation is not dispatched')
  sh(['bash','run_independent_proof.sh'],cwd=b/'n=15/01_COMPLETE_WORKING_PACKAGE')
  sh(['python3','verify_erdos506_f16_99.py'],cwd=b/'n=16/01_REVIEW_READY_PACKAGE')
  sh(['python3','verify_erdos506_global_n_ge_17.py'],cwd=b/'n=17_and_above/01_REVIEW_READY_PACKAGE')
  sh(['python3','run_expensive.py'],cwd=roots['n12'])
  sh(['bash','run_v76_audit.sh'],cwd=roots['B80'])
  sh(['python3','verify_v75.py'],cwd=roots['B81'])
  sh(['python3','verify_v74.py'],cwd=roots['B82'])
  sh(['bash','run_B83_complete_audit.sh'],cwd=roots['B83'])
 print('ERDOS506_FULL_REPLAY=PASSED')
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--full',action='store_true')
 ap.add_argument('--lean-source',type=Path,default=os.environ.get('ERDOS506_LEAN_SOURCE'))
 ap.add_argument('--lean-work-dir',type=Path,default=os.environ.get('ERDOS506_LEAN_WORK_DIR'),help='Isolated formal worktree; reuses only caches accepted by formal/verify.py')
 ap.add_argument('--lean-fresh',action='store_true',help='Also request leanchecker --fresh after the mandatory formal build and axiom audit')
 a=ap.parse_args()
 full(a.lean_source,a.lean_work_dir,a.lean_fresh) if a.full else quick()
