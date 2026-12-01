#!/usr/bin/env python3
"""Regenerate the canonical n=15 h6/D0 supports, all five-families and 13 orbits.

This is the D0 census supplement, not the complete n=15 proof or its terminal
four-block/line searches. It starts with the six canonical D0 degree profiles.
The output directory must be new. No historical census log is used as input.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
import datetime as dt
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re
import subprocess
import sys
import time

SUPPORT_SOURCE = '5d08f3dbcdff97885e73b317edbf1f0bc66e134c0532b85d07d0aee805b9d10e'
CENSUS_SOURCE = '657ada987c549e0d8814fd1c49aad1435ea6797326d60d9a45073d2d1fa37e74'
SUPPORT_HASHES = [
    'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    'a0f3250b3adbb6a3e57ea1d08d2c43ffacbbb06b04a80c3bc72acb6612a5210a',
    'd86cd96a364779b927b0d3f0b40f0c68904740de2065d5966dddf6281540347d',
    '7267079ad0074edd8338e555eca68c7f229f05010e0b74095e0c3c7e0632e9c4',
    '6e9d8a16b8e1fe696a869d4de685d6f8573b42617a3961cb6b128642a8d601df',
    '528ab1dcc0c283076f7eed325636655ea8f645b72b5eb65d2ab5ddf7adf6d6da',
]
SUPPORT_COUNTS = [0,1,1,5,1,6]
CUBE = (0,3,3,12,12,21,22,25,26,37,38,41,42,48,48)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def main():
    require(not sys.flags.optimize, 'Run without Python -O/-OO or PYTHONOPTIMIZE.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--package', type=Path, required=True,
                        help='The extracted recovered_m6_full_independent directory')
    parser.add_argument('--output', type=Path, required=True, help='A new output directory')
    parser.add_argument('--cxx', default='g++')
    args = parser.parse_args()
    package, output = args.package.resolve(), args.output.resolve()
    support_source = package/'enumerate_h6_D0_design_orbits.cpp'
    census_source = Path(__file__).resolve().with_name('regenerate_n15_d0_fives.cpp')
    require(digest(support_source) == SUPPORT_SOURCE, 'Canonical support generator hash mismatch.')
    require(digest(census_source) == CENSUS_SOURCE, 'Independent five-family generator hash mismatch.')
    require(not output.exists(), '--output must not already exist.')
    output.mkdir(parents=True)
    supports, fresh = output/'supports', output/'families'
    supports.mkdir(); fresh.mkdir()
    report = {'status':'RUNNING','scope':'canonical h6/D0 support and five-family census; '
              'terminal four-block/line searches are separate','started_utc':now(),
              'source_sha256':{'support_generator':SUPPORT_SOURCE,'five_family_generator':CENSUS_SOURCE},
              'steps':[]}

    def save():
        (output/'status.json').write_text(json.dumps(report,indent=2)+'\n')

    def run(name, command, cwd):
        start = time.monotonic()
        log = output/(name+'.log')
        with log.open('wb') as stream:
            result = subprocess.run(list(map(str,command)),cwd=cwd,stdout=stream,stderr=subprocess.STDOUT)
        report['steps'].append({'name':name,'command':list(map(str,command)),
                               'returncode':result.returncode,
                               'elapsed_seconds':round(time.monotonic()-start,4),
                               'log':log.name,'log_sha256':digest(log)})
        save()
        require(result.returncode == 0, name+' failed; see '+str(log))
        return log.read_text()

    save()
    try:
        support_binary, census_binary = output/'enumerate_supports', output/'enumerate_five_families'
        run('compile_supports',[args.cxx,'-O3','-std=c++17',support_source,'-o',support_binary],output)
        run('regenerate_supports',[support_binary],supports)
        for profile,(expected,count) in enumerate(zip(SUPPORT_HASHES,SUPPORT_COUNTS)):
            path = supports/f'h6_D0_profile{profile}_orbits.bin'
            require(digest(path)==expected and path.stat().st_size==16*count,
                    'Fresh support census differs at profile '+str(profile))
        run('compile_five_families',[args.cxx,'-O3','-std=c++17',census_source,'-o',census_binary],output)
        text = run('enumerate_five_families',[census_binary,supports,fresh],output)
        require('N15_D0_FRESH_FIVE_FAMILY_ENUMERATION=PASSED supports=14' in text,
                'Complete support-census marker absent.')

        # Verify every support/target, not merely the four nonempty files.
        support_rows = re.findall(r'^SUPPORT profile=(\d+) orbit=(\d+) candidates=(\d+) max_family=(\d+)$',text,re.M)
        expected_ids = {(p,i) for p,count in enumerate(SUPPORT_COUNTS) for i in range(count)}
        require(len(support_rows)==14 and {(int(p),int(i)) for p,i,_,_ in support_rows}==expected_ids,
                'Not all 14 support orbits were searched.')
        rows = re.findall(r'^CENSUS profile=(\d+) orbit=(\d+) t=(\d+) count=(\d+) nodes=(\d+) seconds=',text,re.M)
        table = {(int(p),int(i),int(t)):int(n) for p,i,t,n,_ in rows}
        require(len(table)==len(rows),'Duplicate census target.')
        positive = {14:768,15:96,16:192,17:24}
        expected_targets = set()
        for p,i,_,maximum in support_rows:
            p,i,maximum = map(int,(p,i,maximum))
            require(maximum<24,'No certified hereditary upper bound below 24.')
            for target in range(12,maximum+1):
                expected_targets.add((p,i,target))
                expected = positive.get(target,0) if (p,i)==(5,1) else 0
                require(table.get((p,i,target))==expected,'Unexpected residue census result.')
        require(set(table)==expected_targets,'Missing or extra support/target pair.')
        require({int(p.stem.removeprefix('fresh_cube_t')) for p in fresh.glob('fresh_cube_t*.csv')}
                ==set(range(12,20)),'Incomplete cube target-file set.')

        blocks = tuple(s for s in combinations(range(15),5)
                       if all(sum((CUBE[p]>>j)&1 for p in s)<=2 for j in range(6)))
        require(len(blocks)==221,'Unexpected allowable five-block count.')
        index = {s:i for i,s in enumerate(blocks)}
        group, circle_permutations = set(), 0
        for permutation in permutations(range(6)):
            moved = tuple(sum(1<<permutation[j] for j in range(6) if mask>>j&1) for mask in CUBE)
            if Counter(moved)!=Counter(CUBE):
                continue
            circle_permutations += 1
            sources,targets = defaultdict(list),defaultdict(list)
            for i,mask in enumerate(moved): sources[mask].append(i)
            for i,mask in enumerate(CUBE): targets[mask].append(i)
            masks = sorted(sources)
            for choices in product(*(permutations(targets[mask]) for mask in masks)):
                point_permutation = [None]*15
                for mask,choice in zip(masks,choices):
                    for source,target in zip(sources[mask],choice): point_permutation[source]=target
                require(sorted(point_permutation)==list(range(15)),'Bad automorphism.')
                group.add(tuple(point_permutation))
        require(circle_permutations==48 and len(group)==384,'Automorphism census mismatch.')
        actions = [tuple(index[tuple(sorted(p[i] for i in support))] for support in blocks)
                   for p in sorted(group)]

        def families(path,target):
            values = []
            for line in path.read_text().splitlines():
                if not line.strip(): continue
                ids = tuple(sorted(map(int,line.split(','))))
                require(len(ids)==len(set(ids))==target and min(ids)>=0 and max(ids)<len(blocks),
                        'Malformed family in '+str(path))
                require(all(len(set(blocks[i])&set(blocks[j]))<=2 for i,j in combinations(ids,2)),
                        'Incompatible five-blocks.')
                degrees = [sum(point in blocks[i] for i in ids) for point in range(15)]
                require(all(7*degrees[p]+12*CUBE[p].bit_count()<=88 for p in range(15)),
                        'Pointwise capacity exceeded.')
                require(sum((1-d)%3 for d in degrees)<=target-12,'Residue inequality violated.')
                values.append(ids)
            require(len(values)==len(set(values)),'Duplicate labelled family in '+str(path))
            return set(values)

        cases = []
        for target,count in positive.items():
            fresh_file = fresh/f'fresh_cube_t{target}.csv'
            archived_file = package/f'h6_D0_survivor_t{target}_families.txt'
            representative_file = package/f'h6_D0_t{target}_orbit_reps.txt'
            generated,archived,reps = (families(path,target)
                                      for path in (fresh_file,archived_file,representative_file))
            require(generated==archived and len(generated)==count,'Fresh and archived family censuses differ.')
            union,orbit_sizes = set(),[]
            for representative in sorted(reps):
                orbit = {tuple(sorted(action[i] for i in representative)) for action in actions}
                require(not union&orbit and orbit<=generated,'Overlapping or extraneous archived orbit.')
                union |= orbit; orbit_sizes.append(len(orbit))
            require(union==generated,'Retained representatives do not cover the full fresh census.')
            cases.append({'target':target,'labelled_families':count,'orbits':len(reps),
                          'orbit_sizes':orbit_sizes,'fresh_sha256':digest(fresh_file),
                          'archived_family_sha256':digest(archived_file),
                          'archived_representative_sha256':digest(representative_file)})
        for target in (12,13,18,19):
            require(not families(fresh/f'fresh_cube_t{target}.csv',target),'Unexpected nonempty cube target.')
        require(sum(case['orbits'] for case in cases)==13,'Expected 13 five-family orbits.')
        report.update(status='PASSED',finished_utc=now(),support_orbits=14,
                      support_record_counts=SUPPORT_COUNTS,checked_residue_targets=len(table),
                      allowed_five_blocks=221,circle_permutations=48,point_automorphisms=384,
                      labelled_families=1080,five_family_orbits=13,cases=cases,
                      terminal_searches='NOT_RUN_BY_THIS_CENSUS_SUPPLEMENT')
        save()
    except Exception as error:
        report.update(status='FAILED',finished_utc=now(),error=repr(error));save();raise
    print('N15_D0_CENSUS_SUPPLEMENT=PASSED supports=14 labelled_families=1080 orbits=13')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
