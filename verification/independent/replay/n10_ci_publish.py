#!/usr/bin/env python3
"""Preserve a successfully aggregated CI replay on a new review branch."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):
            h.update(block)
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--evidence',type=Path,required=True)
    p.add_argument('--groups',type=Path,required=True)
    p.add_argument('--manifest',type=Path,required=True)
    args=p.parse_args()
    report=json.loads((args.evidence/'RESULTS.json').read_text())
    require(report['status']=='PASSED','Aggregator did not pass')
    run,attempt=os.environ['GITHUB_RUN_ID'],os.environ['GITHUB_RUN_ATTEMPT']
    require(run.isdigit() and attempt.isdigit(),'Invalid run identity')
    branch='audit/n10-ci-'+run+'-'+attempt
    target=Path('verification/audit/2026-12-01/n10-cake-ci')/(run+'-'+attempt)
    require(not target.exists(),'Do not overwrite earlier evidence')
    target.mkdir(parents=True)
    for source in sorted(args.evidence.iterdir()):
        if source.is_file():
            shutil.copy2(source,target/source.name)
    shutil.copy2(args.manifest,target/'manifest.json')
    packed=target/'n10-ci-evidence.zip'
    entries=[]
    with zipfile.ZipFile(packed,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for source in sorted(args.groups.rglob('*')):
            if not source.is_file():
                continue
            relative='groups/'+str(source.relative_to(args.groups))
            z.write(source,relative)
            entries.append({'path':relative,'bytes':source.stat().st_size,'sha256':sha(source)})
        z.write(args.manifest,'manifest.json')
    require(packed.stat().st_size < 90*(1<<20),'Evidence ZIP exceeds the reviewed Git blob size limit')
    record={'status':'VALIDATED_EVIDENCE_PREPARED','source_commit':os.environ['GITHUB_SHA'],
            'run_id':run,'run_attempt':attempt,'review_branch':branch,
            'workflow_url':'https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+run,
            'archive':{'name':packed.name,'bytes':packed.stat().st_size,'sha256':sha(packed)},
            'group_artifacts':entries,
            'scope':'Fresh canonical n10 evidence only; not final completion of the whole project audit.'}
    (target/'PUBLICATION.json').write_text(json.dumps(record,indent=2)+'\n')
    # The imported aggregate manifest must not hash its own previous contents.
    paths=[x for x in sorted(target.rglob('*')) if x.is_file() and x != target/'SHA256SUMS']
    (target/'SHA256SUMS').write_text(''.join(sha(x)+'  '+str(x.relative_to(target))+'\n' for x in paths))
    commands=[
        ['git','diff','--exit-code','HEAD'],
        ['git','switch','-c',branch],
        ['git','config','user.name','github-actions[bot]'],
        ['git','config','user.email','41898282+github-actions[bot]@users.noreply.github.com'],
        ['git','add','-f','--',str(target)],
        ['git','commit','-m','Preserve validated n10 CakeML replay evidence for run '+run],
        ['git','push','origin','HEAD:refs/heads/'+branch]]
    for command in commands:
        subprocess.run(command,check=True)
    print('N10_CI_EVIDENCE_BRANCH='+branch,flush=True)

if __name__=='__main__':
    main()
