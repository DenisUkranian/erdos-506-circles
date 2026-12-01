#!/usr/bin/env python3
import hashlib,json,shutil,subprocess,time
from pathlib import Path
if not __debug__:raise SystemExit('Optimized Python execution is unsupported')
W=Path(__file__).resolve().parents[1];O=W/'results/local-and-B83';O.mkdir(parents=True,exist_ok=True);records=[]
def run(name,cmd,cwd):
 p=O/(name+'.log');t=time.time()
 with p.open('w') as f:z=subprocess.run(list(map(str,cmd)),cwd=cwd,stdout=f,stderr=subprocess.STDOUT)
 r={'name':name,'command':list(map(str,cmd)),'cwd':str(cwd),'returncode':z.returncode,'seconds':round(time.time()-t,3),'log':str(p),'log_sha256':hashlib.sha256(p.read_bytes()).hexdigest()};records.append(r);(O/'progress.json').write_text(json.dumps(records,indent=2)+'\n');print(json.dumps(r),flush=True);assert z.returncode==0,r;return p.read_text()
b83=W/'fresh/B83';script=(b83/'run_B83_complete_audit.sh').read_text();assert script.count('--workers 5')==4
wrapper=b83/'run_reaudit_serial.sh';wrapper.write_text(script.replace('--workers 5','--workers 1'))
out=run('B83-fresh',['bash',wrapper],b83);assert 'ERDOS506_N13_B83_COMPLETE=PASSED' in out
(O/'B83-status.json').write_text(json.dumps({'status':'PASSED','fresh':True,'wrapper_only_change':'rooted worker count 5 to1; mathematical sources untouched','run':records[-1]},indent=2)+'\n')
local=W/'fresh/local63';original=next((W/'local63').iterdir());shutil.copytree(original,local,dirs_exist_ok=True)
run('local63-compile',['g++','-O3','-std=c++17',local/'root_allowable.cpp','-o',local/'root_allowable'],local)
out=run('local63-fresh',['python3','-u','run_root_classification.py','600','1'],local);assert 'FINAL jobs 1560 yes 0 no 1560 to 0' in out
out=run('local63-independent-aggregation',['python3','verify_root_classification.py','root_classification_progress.json','n13_local_impossible_41.tsv'],local);assert 'TOTAL_INSTANCES 1560' in out and 'ERDOS506_LOCAL_41_ROOT_CLASSIFICATION=PASSED' in out
(O/'summary.json').write_text(json.dumps({'status':'PASSED','fresh':True,'cached_results_used':False,'B83':'PASSED','local41_rooted_jobs':1560,'local41_NO':1560,'local41_timeouts':0,'commands':records},indent=2)+'\n')
print('FRESH_B83_AND_LOCAL63=PASSED',flush=True)
