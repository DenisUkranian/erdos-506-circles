#!/usr/bin/env python3
"""Regenerate all n13 B82 pure/mixed searches, bypassing retained JSON logs."""
import hashlib,importlib.util,json,re,subprocess,time,sys
from pathlib import Path

if not __debug__:
    raise SystemExit('Optimized Python execution is unsupported')
W=Path(__file__).resolve().parents[1];R=W/'fresh/B82';O=W/'results/B82';O.mkdir(parents=True,exist_ok=True);started=time.time();results=[]
completed={r['name']:r for r in json.loads((O/'progress.json').read_text())} if '--continue-current' in sys.argv else {}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(n,x):(O/n).write_text(json.dumps(x,indent=2)+'\n')
def run(n,c,timeout=7200):
 if n in completed:
  r=completed[n];p=Path(r['log']);assert r['command']==list(map(str,c)) and r['returncode']==0 and digest(p)==r['sha256'];results.append(r);print('CONTINUE_CURRENT_REAUDIT_STAGE='+n,flush=True);return p.read_text()
 p=O/(n+'.log');t=time.time();r={'name':n,'command':list(map(str,c)),'cwd':str(O),'log':str(p),'started':t}
 try:
  with p.open('w') as f:z=subprocess.run(r['command'],cwd=O,stdout=f,stderr=subprocess.STDOUT,timeout=timeout)
  r['returncode']=z.returncode
 except subprocess.TimeoutExpired:r['returncode']=124
 r['seconds']=round(time.time()-t,3);r['sha256']=digest(p);results.append(r);write('progress.json',results);print(json.dumps({'name':n,'rc':r['returncode'],'seconds':r['seconds']}),flush=True);assert r['returncode']==0,r;return p.read_text()
allowed=R/'allowed214.tsv';rows=[tuple(map(int,x.split())) for x in allowed.read_text().splitlines() if x.strip()];assert len(rows)==214
# Compute the obligatory D point directly for all pure profiles.
Ds={}
for k in range(10,18):
 b3=14+2*k;b4=68-3*k;opts=[r for r in rows if r[3]==0 and r[0]<=b3 and r[1]<=b4 and r[2]<=k]
 dp={(0,0,0,0)}
 for _ in range(13):
  nd=set()
  for a,b,c,D in dp:
   for r in opts:
    q=(a+r[0],b+r[1],c+r[2],D+(r[:3]==(9,7,6)))
    if q[0]<=3*b3 and q[1]<=4*b4 and q[2]<=5*k:nd.add(q)
  dp=nd
 vals=sorted({x[3] for x in dp if x[:3]==(3*b3,4*b4,5*k)});assert vals and min(vals)>0,(k,vals);Ds[k]=vals
write('D-point-regeneration.json',Ds)
pure=O/'pure';line=O/'line22';mixed=O/'mixed';family=O/'pure-families.txt'
for n,src,exe in [('compile-pure',R/'pure/enumerate_B82_k14_case.cpp',pure),('compile-line22',R/'pure/k14_v72/verify_B82_k14_four_line22.cpp',line),('compile-mixed',R/'mixed/verify_profile_large_exact.cpp',mixed)]:run(n,['g++','-O3','-std=c++17',src,'-o',exe])
txt=run('pure-all',[pure,allowed,'--out='+str(family)])
mm=re.findall(r'profile=\((\d+),(\d+),(\d+),0\) local_cases=(\d+) .* completed=(\d+) survivor=(\d+)',txt)
assert len(mm)==8,txt
expected={10:1,11:11,12:36,13:111,14:134,15:92,16:29,17:5}
for b3,b4,k,n,f,s in mm:
 k=int(k);assert int(n)==expected[k] and int(s)==0
 # completed counts candidates before the D-histogram filter; emitted families are checked below.
assert sum(int(x[3]) for x in mm)==419
fam=[tuple(map(int,x.split())) for x in family.read_text().splitlines() if x.strip()];old=[tuple(map(int,x.split())) for x in (R/'pure/k14_v72/all_unique_families.txt').read_text().splitlines() if x.strip()]
assert len(fam)==6 and all(len(x)==14 for x in fam) and set(fam)==set(old),(len(fam),len(old))
line_txt=run('line22-all',[line,allowed,family,O/'line22-witness.txt'])
assert re.search(r'^FINAL systems=6 line22_survivors=0 nodes=47219269 full_four_families=7104 line_tests=7104 line_nodes=1741164$',line_txt,re.M),line_txt[-1000:]
assert (O/'line22-witness.txt').read_text()==''
spec=importlib.util.spec_from_file_location('deg',R/'mixed/enumerate_degree_cases_exact.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
assert len(m.three_reps(13))==3
tables=[];totprocessed=0;totnodes=0
for k in (5,6,7):
 prof=(30+2*k,49-3*k,k,3)
 for rep,H in enumerate(m.three_reps(13)):
  C,M=m.enumerate_cases(13,prof,H,rows);old=[tuple(map(int,l.split()))[-13:] for l in (R/f'mixed/B82_k{k}_rep{rep}.tsv').read_text().splitlines()[1:] if l.strip()];assert C==old,(k,rep,len(C),len(old))
  table=O/f'B82_k{k}_rep{rep}.tsv';header='n\tb3\tb4\tb5\tb6\trep\t'+'\t'.join(f'd{i}' for i in range(13));table.write_text(header+'\n'+''.join('\t'.join(map(str,[13,*prof,rep,*d]))+'\n' for d in C))
  tables.append(M);hs=';'.join(','.join(map(str,h)) for h in H)
  for st in range(1,len(C)+1,120):
   en=min(len(C),st+119);txt=run(f'k{k}_r{rep}_{st}_{en}',[mixed,'13',*map(str,prof),hs,allowed,table,str(st),str(en),'--classify'])
   mm=re.findall(r'^FINAL=NO processed=(\d+) total_cases=(\d+) nodes5=(\d+) survivors=0$',txt,re.M);assert len(mm)==1 and int(mm[0][0])==en-st+1 and int(mm[0][1])==len(C),txt[-1000:]
   assert len(re.findall(r'^case=\d+ .* result=NO$',txt,re.M))==en-st+1
   totprocessed+=int(mm[0][0]);totnodes+=int(mm[0][2])
assert totprocessed==4741
write('summary.json',{'status':'PASSED','fresh':True,'cached_results_used':False,'pure_cases':419,'pure_unique_families':6,'full_four_families':7104,'line22_survivors':0,'mixed_degree_cases':totprocessed,'mixed_nodes5':totnodes,'mixed_tables':tables,'D_point_sets':Ds,'commands':results,'elapsed_seconds':round(time.time()-started,3)})
print('FRESH_B82_COMPLETE=PASSED pure_cases=419 mixed_degree_cases=4741 full_four=7104',flush=True)
