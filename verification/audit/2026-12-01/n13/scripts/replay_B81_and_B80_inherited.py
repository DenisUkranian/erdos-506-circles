#!/usr/bin/env python3
"""Fresh B81 degree-family regeneration and terminals, plus inherited B80 checks.
Requires degree tables regenerated in this audit, and waits for the independent
B80 residual run so that the total heavy-worker budget remains bounded.
"""
import concurrent.futures,hashlib,json,re,subprocess,time,sys
from pathlib import Path
if not __debug__:raise SystemExit('Optimized Python execution is unsupported')
W=Path(__file__).resolve().parents[1];R=W/'fresh/B81';O=W/'results/B81';O.mkdir(parents=True,exist_ok=True)
while not (W/'results/B80/summary.json').exists():time.sleep(5)
while not (O/'degree-regeneration.json').exists():time.sleep(2)
started=time.time();records=[]
k11=next((R/'nested').rglob('verify_B81_fixed_five_line21_128.cpp')).parent
k13=next((R/'nested').rglob('verify_k13_corrected.cpp')).parent
k12=next((R/'nested').rglob('verify_B81_fixed_five_line21.cpp')).parent
allowed=R/'lower/allowed214.tsv';assert sum(bool(x.strip()) for x in allowed.read_text().splitlines())==214
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(n,x):
 p=O/n;t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(x,indent=2)+'\n');t.replace(p)
def run(n,cmd,cwd=None,timeout=14400):
 p=O/(n+'.log');p.parent.mkdir(parents=True,exist_ok=True);t=time.time();r={'name':n,'command':list(map(str,cmd)),'cwd':str(cwd or O),'log':str(p),'started':t}
 try:
  with p.open('w') as f:z=subprocess.run(r['command'],cwd=cwd or O,stdout=f,stderr=subprocess.STDOUT,timeout=timeout)
  r['returncode']=z.returncode
 except subprocess.TimeoutExpired:r['returncode']=124
 r['seconds']=round(time.time()-t,3);r['log_sha256']=sha(p);return r
exes={}
for n,s,std in [('hfirst',k11/'hfirst5_enumerate.cpp','c++20'),('terminal_dynamic',R/'lower/verify_B81_fixed_five_line21_dynamic.cpp','c++17'),('terminal128',k11/'verify_B81_fixed_five_line21_128.cpp','c++17'),('terminal13',k13/'verify_k13_corrected.cpp','c++20')]:
 exe=O/n;r=run('compile-'+n,['g++','-O3','-std='+std,s,'-o',exe]);assert r['returncode']==0,r;r['source_sha256']=sha(s);records.append(r);exes[n]=exe
write('compile.json',records)
# A negative pair-intersection budget is excluded arithmetically; no abort is
# interpreted as a negative-search certificate.
tasks=[];excluded=[];inputs={};expected={9:384,10:35326,11:13418,12:295,13:172}
for k in range(7,14):
 table=O/f'B81_k{k}_sym.tsv';rows=[tuple(map(int,x.split()))[-13:] for x in table.read_text().splitlines()[1:] if x.strip()];inputs[k]={'table':str(table),'sha256':sha(table),'rows':len(rows)}
 for i,d in enumerate(rows,1):
  slack=k*(k-1)-sum(x*(x-1)//2 for x in d)
  if slack<0:excluded.append({'k':k,'case':i,'degree':d,'pair_slack':slack});continue
  tasks.append((k,i,d))
assert all(x[0] not in (7,8) for x in tasks)
write('pair-slack-exclusions.json',excluded)
results=[]
def one(t):
 k,i,d=t;fam=O/f'families/k{k}_case{i:03d}.systems';fam.parent.mkdir(parents=True,exist_ok=True)
 r=run(f'families/k{k}_case{i:03d}',[exes['hfirst'],str(k),','.join(map(str,d)),fam]);txt=Path(r['log']).read_text();mm=re.findall(r'^slack=(\d+) hpatterns=(\d+) hcanonical=(\d+) onodes=(\d+) raw=(\d+) systems=(\d+)$',txt,re.M)
 rows=[tuple(map(int,x.split())) for x in fam.read_text().splitlines() if x.strip()] if fam.exists() else []
 good=r['returncode']==0 and len(mm)==1 and fam.exists() and int(mm[0][5])==len(rows) and len(set(rows))==len(rows)
 for f in rows:
  good=good and len(f)==k and len(set(f))==k and all(0<x<8192 and x.bit_count()==5 and (x&63).bit_count()<=2 for x in f)
  good=good and all((f[a]&f[b]).bit_count()<=2 for a in range(len(f)) for b in range(a))
  good=good and tuple(sum((x>>p)&1 for x in f) for p in range(13))==d
 r.update(k=k,case=i,degree=d,systems=len(rows),family_file=str(fam),family_sha256=sha(fam) if fam.exists() else None,passed=bool(good))
 if mm:r['nodes']=int(mm[0][3])
 return r
def inherited():
 r=run('B80-inherited-heavy',['python3','-u',W/'scripts/replay_B80_inherited.py'],cwd=W/'fresh/B80');txt=Path(r['log']).read_text();r['passed']=r['returncode']==0 and 'B80_INHERITED_FULL_STDOUT_REPLAY=PASSED' in txt;return r
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
 futs=[ex.submit(inherited)]+[ex.submit(one,t) for t in tasks]
 for f in concurrent.futures.as_completed(futs):
  r=f.result();results.append(r);write('enumeration-progress.json',{'completed':len(results),'tasks':len(futs),'passed':sum(x['passed'] for x in results),'results':results})
  print(json.dumps({'completed':len(results),'name':r['name'],'passed':r['passed'],'seconds':r['seconds'],'systems':r.get('systems')}),flush=True)
assert all(x['passed'] for x in results),[x for x in results if not x['passed']]
write('enumeration.json',{'status':'PASSED','fresh':True,'inputs':inputs,'negative_pair_slack':excluded,'runs':results})
terminal=[]
for k in range(9,14):
 runs=sorted([x for x in results if x.get('k')==k],key=lambda r:r['case']);fam=[]
 for r in runs:fam += [tuple(map(int,l.split())) for l in Path(r['family_file']).read_text().splitlines() if l.strip()]
 assert len(fam)==len(set(fam)),(k,'duplicate emitted system')
 combined=O/f'k{k}_fresh_systems.txt';combined.write_text(''.join(' '.join(map(str,f))+'\n' for f in sorted(fam)))
 # Historical comparisons are audit checks, never proof premises.
 oldpath=R/f'lower/k{k}_all_systems.txt' if k<=10 else (k11/'k11_all_systems.txt' if k==11 else (k12/'k12_all_systems.txt' if k==12 else k13/'k13_all_five_systems.txt'))
 if not oldpath.exists() and k==12:
  candidates=[p for p in k12.glob('*systems*.txt')];assert len(candidates)==1,candidates;oldpath=candidates[0]
 old=[tuple(map(int,x.split())) for x in oldpath.read_text().splitlines() if x.strip()]
 assert len(fam)==expected[k],(k,len(fam),expected[k]);assert set(fam)==set(old),(k,'fresh family set differs from retained set')
 # Split independent input systems into bounded chunks, covering every system
 # exactly once. Each invocation must report its exact nonzero input count.
 for part,st in enumerate(range(0,len(fam),1500)):
  sub=fam[st:st+1500];inp=O/f'terminals/k{k}_part{part}.txt';inp.parent.mkdir(parents=True,exist_ok=True);inp.write_text(''.join(' '.join(map(str,f))+'\n' for f in sub));wit=inp.with_suffix('.witness')
  exe=exes['terminal_dynamic'] if k<=10 else exes['terminal128']
  cmd=[exe,str(18+2*k),str(62-3*k),str(k),allowed,inp,wit] if k<=12 else [exes['terminal13'],allowed,inp,wit]
  terminal.append((k,part,len(sub),cmd,wit))
def terminal_one(t):
 k,part,n,cmd,wit=t;r=run(f'terminal_k{k}_part{part}',cmd);txt=Path(r['log']).read_text()
 pattern=r'^FINAL systems=(\d+) survivors=(\d+) nodes=(\d+) full=(\d+) line_tests=(\d+) line_nodes=(\d+)$' if k<=10 else r'^FINAL systems=(\d+) line21_survivors=(\d+) nodes=(\d+) full_four_families=(\d+) line_tests=(\d+) line_nodes=(\d+)$'
 mm=re.findall(pattern,txt,re.M);r['passed']=r['returncode']==0 and len(mm)==1 and int(mm[0][0])==n and int(mm[0][1])==0 and wit.exists() and not wit.read_text().strip();r.update(k=k,part=part,input_systems=n)
 if mm:r.update(systems=int(mm[0][0]),survivors=int(mm[0][1]),nodes=int(mm[0][2]),full=int(mm[0][3]),line_tests=int(mm[0][4]),line_nodes=int(mm[0][5]))
 return r
termresults=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
 for r in ex.map(terminal_one,terminal):
  termresults.append(r);write('terminal-progress.json',termresults);print(json.dumps({'terminal':r['name'],'passed':r['passed'],'seconds':r['seconds']}),flush=True)
assert all(r['passed'] for r in termresults)
for k,n in expected.items():assert sum(r['systems'] for r in termresults if r['k']==k)==n
assert sum(r['full'] for r in termresults if r['k']==13)==42
assert all(r['full']==0 for r in termresults if r['k']!=13)
write('summary.json',{'status':'PASSED','fresh':True,'cached_archive_results_used':False,'degree_inputs':inputs,'five_system_counts':expected,'negative_pair_slack_cases':len(excluded),'enumeration':results,'terminals':termresults,'compile':records,'elapsed_seconds':round(time.time()-started,3)})
print('FRESH_B81_AND_B80_INHERITED=PASSED',flush=True)
