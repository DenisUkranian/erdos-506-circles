#!/usr/bin/env python3
"""Package finite replay evidence and publish validated results to a review branch."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import zipfile

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):
            h.update(block)
    return h.hexdigest()

def pack(output,destination):
    require(output.is_dir(),'No finite evidence directory')
    destination.mkdir(parents=True,exist_ok=False)
    included,excluded=[],[]
    for path in sorted(output.rglob('*')):
        relative=str(path.relative_to(output))
        if path.is_symlink():
            excluded.append({'path':relative,'kind':'symlink','target':os.readlink(path)})
            continue
        if not path.is_file():
            continue
        row={'path':relative,'bytes':path.stat().st_size,'sha256':digest(path)}
        with path.open('rb') as f:
            executable=f.read(4)==b'\x7fELF'
        if executable or (path.stat().st_size>8*(1<<20) and path.suffix not in {'.json','.log','.txt','.md','.py','.cpp','.csv'}):
            excluded.append(row)
        else:
            included.append(row)
    require(any(row['path']=='RESULTS.json' for row in included),'No finite result record')
    index={'schema':'erdos506-finite-ci-evidence-v1','included':included,'excluded':excluded,
           'scope':'Logs, results, sources and bounded fixtures; executables and large binary data explicitly excluded.'}
    data=json.dumps(index,indent=2)+'\n'
    (destination/'FILES.json').write_text(data)
    archive=destination/'finite-ci-evidence.zip'
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for row in included:
            z.write(output/row['path'],row['path'])
        z.writestr('FILES.json',data)
    shutil.copy2(output/'RESULTS.json',destination/'RESULTS.json')
    archive_sha,results_sha=digest(archive),digest(output/'RESULTS.json')
    (destination/'SHA256SUMS').write_text(archive_sha+'  '+archive.name+'\n'
                                         +results_sha+'  RESULTS.json\n'
                                         +digest(destination/'FILES.json')+'  FILES.json\n')
    with open(os.environ['GITHUB_OUTPUT'],'a') as f:
        f.write('artifact_sha256='+archive_sha+'\n')
        f.write('results_sha256='+results_sha+'\n')
        f.write('artifact_name=finite-evidence-'+os.environ['GITHUB_RUN_ID']+'-'+os.environ['GITHUB_RUN_ATTEMPT']+'\n')
    print('FINITE_CI_EVIDENCE_PACKAGED bytes='+str(archive.stat().st_size),flush=True)

def publish(source,expected,expected_results):
    archive=source/'finite-ci-evidence.zip'
    require(digest(archive)==expected,'Downloaded finite archive SHA differs from producing job output')
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        require(len(names)==len(set(names)),'Duplicate evidence member')
        for name in names:
            path=PurePosixPath(name)
            require(not path.is_absolute() and '..' not in path.parts and '\\' not in name,'Unsafe evidence member')
        index=json.loads(z.read('FILES.json'))
        require(index['schema']=='erdos506-finite-ci-evidence-v1','Unexpected evidence schema')
        expected_files={row['path']:row for row in index['included']}
        require(len(expected_files)==len(index['included']),'Duplicate included-file record')
        require(set(names)==set(expected_files)|{'FILES.json'},'Evidence member inventory differs')
        for name,row in expected_files.items():
            data=z.read(name)
            require(len(data)==row['bytes'] and hashlib.sha256(data).hexdigest()==row['sha256'],'Changed evidence file: '+name)
        raw=z.read('RESULTS.json')
        require(hashlib.sha256(raw).hexdigest()==expected_results,'Result differs from producing job output')
        report=json.loads(raw)
        require(report['status']=='PASSED','Finite replay did not pass')
        run,attempt=os.environ['GITHUB_RUN_ID'],os.environ['GITHUB_RUN_ATTEMPT']
        require(run.isdigit() and attempt.isdigit(),'Invalid workflow identity')
        require(report['source_commit']==os.environ['GITHUB_SHA'] and str(report['run_id'])==run,'Cross-source/run result')
        target=Path('verification/audit/2026-12-01/finite-ci')/(run+'-'+attempt)
        require(not target.exists(),'Do not overwrite earlier evidence')
        target.mkdir(parents=True)
        (target/'RESULTS.json').write_bytes(raw)
        (target/'FILES.json').write_bytes(z.read('FILES.json'))
        if 'REPORT.md' in names:
            (target/'REPORT.md').write_bytes(z.read('REPORT.md'))
    require(archive.stat().st_size<90*(1<<20),'Evidence ZIP exceeds reviewed Git blob size limit')
    shutil.copy2(archive,target/archive.name)
    branch='audit/finite-ci-'+run+'-'+attempt
    record={'status':'VALIDATED_EVIDENCE_PREPARED','source_commit':os.environ['GITHUB_SHA'],
            'run_id':run,'run_attempt':attempt,'replay_run_attempt':report.get('run_attempt'),'review_branch':branch,
            'workflow_url':'https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+run,
            'archive_sha256':expected,'results_sha256':expected_results,
            'scope':'Fresh finite replay supplement; n10 SAT, n12, n13 and Lean have separate evidence.'}
    (target/'PUBLICATION.json').write_text(json.dumps(record,indent=2)+'\n')
    files=[p for p in sorted(target.iterdir()) if p.is_file()]
    (target/'SHA256SUMS').write_text(''.join(digest(p)+'  '+p.name+'\n' for p in files))
    for command in [
        ['git','diff','--exit-code','HEAD'],
        ['git','switch','-c',branch],
        ['git','config','user.name','github-actions[bot]'],
        ['git','config','user.email','41898282+github-actions[bot]@users.noreply.github.com'],
        ['git','add','-f','--',str(target)],
        ['git','commit','-m','Preserve fresh finite replay evidence for run '+run],
        ['git','push','origin','HEAD:refs/heads/'+branch]]:
        subprocess.run(command,check=True)
    print('FINITE_CI_EVIDENCE_BRANCH='+branch,flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['pack','publish'])
    p.add_argument('--output',type=Path)
    p.add_argument('--destination',type=Path)
    p.add_argument('--source',type=Path)
    p.add_argument('--artifact-sha256')
    p.add_argument('--results-sha256')
    args=p.parse_args()
    if args.mode=='pack':
        require(args.output is not None and args.destination is not None,'Missing packaging paths')
        pack(args.output.resolve(),args.destination.resolve())
    else:
        require(args.source is not None and args.artifact_sha256 and args.results_sha256,'Missing publication pins')
        publish(args.source.resolve(),args.artifact_sha256,args.results_sha256)

if __name__=='__main__':
    main()
