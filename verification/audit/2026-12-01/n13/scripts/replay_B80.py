#!/usr/bin/env python3
"""Fresh n13 B80 degree regeneration and full residual search; no cached results."""
import concurrent.futures,hashlib,importlib.util,json,re,subprocess,time
from pathlib import Path

if not __debug__:
    raise SystemExit('Optimized Python execution is unsupported')
W=Path(__file__).resolve().parents[1]; R=W/'fresh/B80'; O=W/'results/B80'; O.mkdir(parents=True,exist_ok=True)
started=time.time(); stages=[]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(name,obj):
 p=O/name;t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(obj,indent=2)+'\n');t.replace(p)
def run(name,cmd,cwd=None,timeout=7200):
 log=O/(name+'.log');t=time.time();r={'name':name,'command':list(map(str,cmd)),'cwd':str(cwd or R),'log':str(log),'started':t}
 try:
  with log.open('w') as f:p=subprocess.run(r['command'],cwd=cwd or R,stdout=f,stderr=subprocess.STDOUT,timeout=timeout)
  r['returncode']=p.returncode
 except subprocess.TimeoutExpired:r['returncode']=124
 r['elapsed_seconds']=round(time.time()-t,3);r['sha256']=digest(log);return r
cpp=R/'fresh/verify_profile_large_exact.cpp';exe=O/'solver'
r=run('compile',['g++','-O3','-std=c++17',cpp,'-o',exe]);assert r['returncode']==0,r;stages.append(r)
spec=importlib.util.spec_from_file_location('degree',R/'fresh/enumerate_degree_cases_exact.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
A=[tuple(map(int,x.split())) for x in (R/'fresh/allowed214.tsv').read_text().splitlines() if x.strip()]
expected={(7,0):58,(7,1):40,(7,2):8,(8,0):124,(8,1):102,(8,2):30,(9,0):104,(9,1):142,(9,2):87}
def canon(d,r):
 if r==0:q=d[6:12]+d[0:6]+d[12:13]
 elif r==1:q=d[0:1]+d[6:11]+d[1:6]+d[11:13]
 else:q=d[0:2]+d[6:10]+d[2:6]+d[10:13]
 return min(tuple(d),tuple(q))
tables=[];tasks=[]
for k in (6,7,8,9,10,11):
 prof=(22+2*k,56-3*k,k,2)
 for rep in range(3):
  C,M=m.enumerate_cases(13,prof,m.high(13,2,rep),A)
  original=R/f'fresh/B80_k{k}_r{rep}.tsv'
  old=[tuple(map(int,l.split()))[-13:] for l in original.read_text().splitlines()[1:] if l.strip()]
  assert C==old,(k,rep,'fresh raw input differs',len(C),len(old))
  S=sorted({canon(d,rep) for d in C});header='n\tb3\tb4\tb5\tb6\trep\t'+'\t'.join(f'd{i}' for i in range(13))
  table=O/f'B80_k{k}_r{rep}_sym.tsv';table.write_text(header+'\n'+''.join('\t'.join(map(str,[13,*prof,rep,*d]))+'\n' for d in S))
  if k in (6,10,11):assert not S
  else:
   assert len(S)==expected[k,rep]
   oldsym=[tuple(map(int,l.split()))[-13:] for l in (R/f'fresh/B80_k{k}_r{rep}_sym.tsv').read_text().splitlines()[1:] if l.strip()]
   assert S==oldsym,(k,rep,'sym input differs')
   H=m.high(13,2,rep);hs=';'.join(','.join(map(str,h)) for h in H);step=8 if k==9 else 20
   for st in range(1,len(S)+1,step):
    en=min(len(S),st+step-1);name=f'k{k}_r{rep}_{st}_{en}'
    tasks.append((name,[exe,'13',*map(str,prof),hs,R/'fresh/allowed214.tsv',table,str(st),str(en),'--classify'],st,en,len(S)))
  tables.append({'k':k,'rep':rep,'raw':len(C),'sym':len(S),'raw_matches':True,'meta':M,'table_sha256':digest(table)})
write('degree-regeneration.json',tables)
print('FRESH_B80_DEGREE_REGENERATION=PASSED tables=18 branches=695 tasks='+str(len(tasks)),flush=True)
results=[]
def one(t):
 name,cmd,st,en,n=t;r=run(name,cmd);txt=(O/(name+'.log')).read_text();mm=re.findall(r'^FINAL=NO processed=(\d+) total_cases=(\d+) nodes5=(\d+) survivors=0$',txt,re.M)
 r.update(start=st,end=en,total_cases=n)
 r['passed']=r['returncode']==0 and len(mm)==1 and int(mm[0][0])==en-st+1 and int(mm[0][1])==n
 if mm:r.update(processed=int(mm[0][0]),nodes5=int(mm[0][2]))
 return r
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
 futures=[ex.submit(one,t) for t in tasks]
 for f in concurrent.futures.as_completed(futures):
  r=f.result();results.append(r);write('progress.json',{'completed':len(results),'tasks':len(tasks),'passed':sum(x['passed'] for x in results),'results':results})
  print(json.dumps({'completed':len(results),'task':r['name'],'passed':r['passed'],'seconds':r['elapsed_seconds']}),flush=True)
assert len(results)==63 and all(r['passed'] for r in results),results
summary={'status':'PASSED','fresh':True,'cached_results_used':False,'source_sha256':digest(cpp),'allowed_sha256':digest(R/'fresh/allowed214.tsv'),'degree_tables':tables,'stages':stages,'tasks':results,'branches':sum(r['processed'] for r in results),'nodes5':sum(r['nodes5'] for r in results),'elapsed_seconds':round(time.time()-started,3)}
assert summary['branches']==695
write('summary.json',summary)
print('FRESH_B80_RESIDUAL_SEARCH=PASSED branches=695 nodes5='+str(summary['nodes5']),flush=True)
