#!/usr/bin/env python3
"""Fresh, fail-closed checks of the two n=12 terminal profiles.

The input reduction is proved in COMPLETE_DOMAIN_PROOF.md and checked by
verify_complete_domain.py. All searches here are freshly executed; saved
positive markers and fixed-order allowable tests are not proof inputs.
"""
import argparse
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from fractions import Fraction
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def load_module(path, name):
    spec=importlib.util.spec_from_file_location(name,path)
    require(spec is not None and spec.loader is not None, f'cannot load {path}')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run_checked(command, log_path):
    result=subprocess.run(command, text=True, capture_output=True)
    log_path.write_text(result.stdout+result.stderr)
    require(result.returncode == 0,
            f'process failed with status {result.returncode}: {command}; see {log_path}')
    return result.stdout


def multiply(left,right):
    result=[0]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            result[i+j]+=a*b
    return result


def main():
    require(__debug__, 'Imported geometric/completion checks require Python assertions enabled')
    parser=argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--output-dir', type=Path)
    parser.add_argument('--json', type=Path)
    args=parser.parse_args()
    root=args.root.resolve()
    out=(args.output_dir or root/'complete_terminal_results').resolve()
    out.mkdir(parents=True,exist_ok=True)
    b65=root/'foundation/03_B65_COMPLETE'
    b66=root/'foundation/04_B66_FRONTIER'
    sources=[b65/'verify_n12_B65_five_fourpack.cpp',
             b65/'verify_n12_B65_geometric_terminal.py',
             b66/'verify_n12_B66_carrier_five_fourpack.cpp',
             b66/'verify_n12_B66_exact_completions.cpp',
             b66/'verify_n12_B66_completion_tables.py']
    source_hashes={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in sources}
    summary={'source_sha256':source_hashes}
    with tempfile.TemporaryDirectory(prefix='erdos506-n12-terminal-') as tmp:
        tmp=Path(tmp)
        executables={}
        for name,source in [('B65_census',sources[0]),('B66_census',sources[2]),
                            ('B66_completions',sources[3])]:
            executable=tmp/name
            run_checked(['g++','-std=c++20','-O3',str(source),'-o',str(executable)],
                        out/f'{name}_compile.log')
            executables[name]=executable

        # Re-establish the disjoint-carrier prerequisite instead of trusting
        # the archived statement that only intersection zero survives.
        b65_cases=[]
        for intersection in range(3):
            stdout=run_checked([str(executables['B65_census']),'0',str(intersection)],
                               out/f'B65_k0_r{intersection}_fresh.log')
            require('STOPPED_AFTER_FIRST' not in stdout, 'incomplete B65 census')
            matches=re.findall(r'^b5=0 t=(\d+) .*?five_systems=(\d+) .*?fourpack_SAT=(\d+) ',
                               stdout,re.MULTILINE)
            require(len(matches)==1, 'malformed B65 census output')
            r,systems,survivors=map(int,matches[0])
            require(r==intersection and systems==1 and survivors==(1 if r==0 else 0),
                    f'unexpected B65 carrier census: {matches}')
            b65_cases.append(dict(intersection=r, systems=systems, survivors=survivors))

        geometric=load_module(sources[1],'_n12_b65_geometric_terminal')
        transcript=io.StringIO()
        with redirect_stdout(transcript):
            carrier_partition=geometric.audit_chord_geometry()
            geometric.audit_gluings(carrier_partition)
            geometric.audit_final_line_obstruction()
        (out/'B65_geometry_fresh.log').write_text(transcript.getvalue())
        require('quartic_real_roots=0 VERIFIED' in transcript.getvalue(),
                'geometric terminal did not finish')
        layer_profiles=Counter()
        for layer in geometric.LAYER_MAPS:
            profile=Counter(mask.bit_count() for mask in layer)
            require(profile==Counter({3:12,4:3}), 'unexpected maximum B65 line layer')
            layer_profiles[(profile[3],profile[4])]+=1
        require(sum(layer_profiles.values())==12, 'missing B65 line layers')
        # Independent positive sum-of-squares certificate for the final
        # quartic: 12p(t)=3(2t^2-3t+1)^2+(3t-1)^2+8 > 0.
        first=multiply([1,-3,2],[1,-3,2])
        second=multiply([-1,3],[-1,3])
        sos=[3*x for x in first]
        for i,x in enumerate(second):sos[i]+=x
        sos[0]+=8
        require(sos==[12,-24,48,-36,12], 'quartic SOS identity failed')
        summary['B65']=dict(carrier_cases=b65_cases,
                            chord_tables=4, perfect_matching_orbits=1,
                            edge_partitions=360, partition_orbits=4,
                            admissible_carrier_types=1, gluings=36,
                            maximum_line_layers=12,
                            each_maximum_layer={'triple_lines':12,'four_point_lines':3},
                            independent_sos='12p=3(2t^2-3t+1)^2+(3t-1)^2+8',
                            status='PASS')

        survivor_path=out/'B66_b5_6_incidence_survivors.txt'
        stdout=run_checked([str(executables['B66_census']),'6',str(survivor_path)],
                           out/'B66_census_fresh.log')
        require('STOPPED_AFTER_FIRST' not in stdout, 'incomplete B66 census')
        matches=re.findall(r'^b5=6 .*?five_systems=(\d+) .*?local_feasible=(\d+) .*?fourpack_SAT=(\d+) ',
                           stdout,re.MULTILINE)
        require(matches==[('31923','8351','8')], 'unexpected B66 census totals')
        families=[tuple(map(int,line.split())) for line in survivor_path.read_text().splitlines()]
        require(len(families)==len(set(families))==8, 'missing or duplicate B66 five-families')
        for family in families:
            require(len(family)==len(set(family))==6, 'bad five-family size')
            require(all(mask.bit_count()==5 and (mask&63).bit_count()<=2 for mask in family),
                    'invalid five-block')
            require(all((a&b).bit_count()<=2 for i,a in enumerate(family) for b in family[i+1:]),
                    'incompatible five-block pair')
        completion_path=out/'B66_b5_6_completions.txt'
        stdout=run_checked([str(executables['B66_completions']),'6',
                            str(survivor_path),str(completion_path)],
                           out/'B66_completions_fresh.log')
        require('b5=6 systems=8 completions=74 ' in stdout,
                'incomplete B66 exact completion census')
        require('global_maximum_line_clique=15 ' in stdout,
                'B66 line bound not established')
        require('exact-completion line terminal: PASSED' in stdout,
                'B66 completion terminal did not finish')
        independent=load_module(sources[4],'_n12_b66_independent_completion_audit')
        counts=defaultdict(int)
        maxima=Counter()
        for line in completion_path.read_text().splitlines():
            values=list(map(int,line.split()))
            require(len(values)==69, 'malformed B66 completion row')
            system,local_id,maximum,*blocks=values
            require(0<=system<8 and local_id==counts[system], 'missing completion index')
            require([m for m in blocks if m.bit_count()==5]==list(families[system]),
                    'completion is attached to the wrong five-family')
            counts[system]+=1
            maxima[maximum]+=1
            independent.audit_completion(blocks,6,maximum)
        require([counts[i] for i in range(8)]==[2,2,2,2,2,31,2,31],
                'unexpected independent completion counts')
        require(maxima==Counter({14:20,15:54}), 'independent line-clique census differs')
        summary['B66']=dict(five_families=31923, locally_feasible=8351,
                            surviving_families=8, exact_completions=74,
                            line_clique_distribution=dict(sorted(maxima.items())),
                            required_line_clique=16, independent_python_audit='PASS',
                            status='PASS')
    summary['status']='N12_COMPLETE_TERMINALS_PASSED'
    encoded=json.dumps(summary,indent=2)+'\n'
    (out/'SUMMARY.json').write_text(encoded)
    if args.json:
        args.json.write_text(encoded)
    print(encoded)


if __name__=='__main__':
    main()
