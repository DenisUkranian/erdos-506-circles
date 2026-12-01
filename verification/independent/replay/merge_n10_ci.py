#!/usr/bin/env python3
"""Independently validate the complete fresh 122-case n=10 CI evidence union."""
from __future__ import annotations
import argparse
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ARCHIVE_SHA = "851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd"
PINS = {
 "generate_erdos506_n10_max5_circle_cnf.py": "d79345f50626befa9d491e60ccb25c281891846151c12859669946dfa4992ec2",
 "verify_erdos506_n10_max5_circle_AA_exact.py": "1fa2e528a88e65088118ff9a1e171ddd1543e55bf431c2ab797313bc4ee59604",
 "verify_erdos506_n10_max5_circle_AB_exact.py": "7ef4a631a11a1bcab406c56919456ba2290cf6d4e18ad2b57bcd2436a9714c43"}
TOOL_COMMITS = {
 "cadical": "f13d74439a5b5c963ac5b02d05ce93a8098018b8",
 "drat": "2e3b2dc0ecf938addbd779d42877b6ed69d9a985",
 "cake": "033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2"}
CAKE_OPTIONS = ["--CML_HEAP_SIZE=1024", "--CML_STACK_SIZE=128"]
CAKE_SUCCESS = b"s VERIFIED UNSAT\n"
CAKE_REJECT = (b"c Checking failed at line:",
               b"c empty clause not derived at end of proof", b"c Input file:")
CONTROLS = [
 ("solver_sat","cadical",["sat.cnf"],10,"s SATISFIABLE",None),
 ("solver_duplicate_unit_sat","cadical",["duplicate-unit-sat.cnf"],10,"s SATISFIABLE",None),
 ("solver_unsat","cadical",["unsat.cnf","valid.drat"],20,"s UNSATISFIABLE",None),
 ("drat_valid","drat_trim",["unsat.cnf","valid.drat","-L","valid.lrat"],0,"s VERIFIED",None),
 ("lrat_valid","lrat_check",["unsat.cnf","valid.lrat"],0,"s VERIFIED UNSAT",True),
 ("drat_rejects_fabrication","drat_trim",["sat.cnf","bad.drat"],1,"s NOT VERIFIED",None),
 ("lrat_rejects_fabrication","lrat_check",["sat.cnf","bad.lrat"],0,None,False),
 ("lrat_rejects_false_empty_one_hint","lrat_check",["duplicate-unit-sat.cnf","false-empty-one-hint.lrat"],0,None,False),
 ("lrat_rejects_false_empty_no_hint","lrat_check",["duplicate-unit-sat.cnf","false-empty-no-hint.lrat"],0,None,False),
 ("lrat_rejects_prefix_epoch","lrat_check",["duplicate-unit-sat.cnf","false-prefix-epoch.lrat"],0,None,False),
 ("trim_valid","drat_trim",["unsat.cnf","valid.drat","-l","valid.core.drat","-C"],0,"s VERIFIED",None),
 ("trim_core_to_lrat","drat_trim",["unsat.cnf","valid.core.drat","-L","core.lrat"],0,"s VERIFIED",None),
 ("lrat_core_valid","lrat_check",["unsat.cnf","core.lrat"],0,"s VERIFIED UNSAT",True),
 ("trim_rejects_fabrication","drat_trim",["sat.cnf","bad.drat","-l","bad.core.drat","-C"],1,"s NOT VERIFIED",None)]
STAGES = [("generate",0,None,None),("solve",20,"s UNSATISFIABLE",None),
          ("drat_trim_core",0,"s VERIFIED",None),("drat_check",0,"s VERIFIED",None),
          ("lrat_check",0,"s VERIFIED UNSAT",True)]
FIXTURES = {
 "sat.cnf":b"p cnf 2 2\n1 2 0\n-1 2 0\n", "unsat.cnf":b"p cnf 1 2\n1 0\n-1 0\n",
 "duplicate-unit-sat.cnf":b"p cnf 1 2\n1 0\n1 0\n", "bad.drat":b"0\n",
 "bad.lrat":b"3 0 1 2 0\n", "false-empty-one-hint.lrat":b"3 0 1 0\n",
 "false-empty-no-hint.lrat":b"3 0 0\n", "false-prefix-epoch.lrat":b"3 1 0 1 -2 0\n4 0 1 0\n"}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def load_json(data):
    return json.loads(data, object_pairs_hook=pairs,
                      parse_constant=lambda value: require(False,"Nonfinite JSON: "+value))

def stream_digest(stream):
    h, size = hashlib.sha256(), 0
    for block in iter(lambda:stream.read(1<<20),b""):
        h.update(block)
        size += len(block)
    return h.hexdigest(), size

def digest(path):
    with Path(path).open("rb") as stream:
        return stream_digest(stream)[0]

def valid_hash(value):
    return isinstance(value,str) and re.fullmatch(r"[0-9a-f]{64}",value) is not None

def safe_path(value):
    require(isinstance(value,str) and value and "\\" not in value,"Invalid path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts
            and str(path)==value and value!=".","Unsafe relative path")
    return value

class Package:
    def __init__(self, archive, path):
        self.archive, self.path = archive, path
        names = archive.namelist()
        require(len(names)==len(set(names)),"Duplicate ZIP member: "+str(path))
        for name in names:
            safe_path(name.rstrip("/"))
        roots = {name.split("/",1)[0] for name in names}
        require(len(roots)==1,"ZIP has multiple roots")
        root = next(iter(roots))
        require(re.fullmatch(r"group-\d{2}",root) is not None,"Wrong ZIP root")
        self.group, self.prefix = int(root[6:]), root+"/"
        require(0<=self.group<12,"Unknown ZIP group")
        self.index = load_json(archive.read(self.prefix+"PACKAGE_INDEX.json"))
        require(self.index["schema"]=="erdos506-n10-ci-package-v1"
                and self.index["group"]==self.group,"Wrong package index")
        tables = []
        for field in ("files","excluded"):
            table = {}
            for row in self.index[field]:
                name = safe_path(row["path"])
                require(name!="PACKAGE_INDEX.json" and name not in table,"Duplicate/recursive index entry")
                require(valid_hash(row["sha256"]) and type(row["bytes"]) is int
                        and row["bytes"]>=0,"Invalid indexed hash/size")
                table[name] = row
            tables.append(table)
        self.files, self.excluded = tables
        require(not set(self.files).intersection(self.excluded),"Overlapping index")
        actual = {name[len(self.prefix):] for name in names if not name.endswith("/")}
        require(actual==set(self.files)|{"PACKAGE_INDEX.json"},"ZIP file inventory differs")
        for name,row in self.files.items():
            with archive.open(self.prefix+name) as stream:
                require(stream_digest(stream)==(row["sha256"],row["bytes"]),"Indexed file changed: "+name)
        require(not any(PurePosixPath(name).suffix in {".json",".log",".cnf"}
                        for name in self.excluded),"Required evidence was excluded")

    def data(self,name):
        safe_path(name)
        require(name in self.files,"Required included file is missing: "+name)
        return self.archive.read(self.prefix+name)

    def json(self,name):
        return load_json(self.data(name))

    def metadata(self,name):
        safe_path(name)
        require(name in self.files or name in self.excluded,"Unindexed artifact: "+name)
        return self.files.get(name,self.excluded.get(name))

    def match(self,name,expected_hash,expected_size):
        row=self.metadata(name)
        require((row["sha256"],row["bytes"])==(expected_hash,expected_size),"Artifact metadata differs: "+name)

def canonical_inventory(package):
    for name,expected in PINS.items():
        require(digest(package/name)==expected,"Changed canonical source: "+name)
    result={}
    for branch in ("AA","AB"):
        path=package/("verify_erdos506_n10_max5_circle_"+branch+"_exact.py")
        spec=importlib.util.spec_from_file_location("aggregate_"+branch,path)
        module=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        entries=module.exhaustive_cases()
        require(len(entries)==len({name for name,_ in entries})==61,"Bad schedule")
        for name,extra in entries:
            result[branch+"_"+name]=(branch,name,list(map(str,extra)))
    require(len(result)==122,"Wrong canonical count")
    return result

def check_log(package,step,folder,code,marker,cake):
    name=step["name"]
    out_path,err_path=folder+"/"+name+".log",folder+"/"+name+".stderr.log"
    require(step["status"]=="PASSED" and type(step["returncode"]) is int
            and step["returncode"]==code and step["expected_returncode"]==code
            and step["required_marker"]==marker,"Wrong command result: "+name)
    require(step["log"]==step["stdout_log"]==out_path
            and step["stderr_log"]==err_path,"Unexpected log path")
    out,err=package.data(out_path),package.data(err_path)
    require(step["log_sha256"]==step["stdout_sha256"]==hashlib.sha256(out).hexdigest()
            and step["stderr_sha256"]==hashlib.sha256(err).hexdigest(),"Log hash differs")
    if cake is True:
        require(out==CAKE_SUCCESS and err==b"","CakeML did not accept exactly")
    elif cake is False:
        require(out==b"" and err.startswith(CAKE_REJECT)
                and CAKE_SUCCESS.strip() not in err,"CakeML rejection control failed")
    elif marker is not None:
        require(re.search(rb"^"+re.escape(marker.encode())+rb"$",out,re.M) is not None,
                "Required stdout marker is absent")
    if cake is not None:
        require(step["checker_kind"]=="cake_lpr" and step["expected_acceptance"] is cake
                and step["accepted"] is cake and step["stderr_empty_required"] is cake
                and step["stdout_exact_required"]==(CAKE_SUCCESS.decode() if cake else ""),
                "Changed CakeML command contract")

def invocation_options(command):
    require(isinstance(command,list) and all(isinstance(x,str) for x in command)
            and len(command)>4 and command[1:3]==["-I","-B"]
            and PurePosixPath(command[3]).name=="run_n10_certified.py","Unexpected runner invocation")
    allowed={"--package","--cadical","--drat-trim","--lrat-check","--output",
             "--jobs","--seed","--cake-heap-mib","--cake-stack-mib","--proof-lock"}
    options,selected,i={},[],4
    while i<len(command):
        key=command[i]
        if key=="--trim-first":
            require(key not in options,"Repeated trim flag")
            options[key],i=True,i+1
            continue
        require((key in allowed or key=="--case") and i+1<len(command),"Unknown/incomplete option")
        value=command[i+1]
        require(value and not value.startswith("--"),"Missing runner option value")
        if key=="--case":
            selected.append(value)
        else:
            require(key not in options,"Repeated runner option")
            options[key]=value
        i+=2
    return options,selected

def proof_metadata(value):
    require(valid_hash(value["sha256"]) and type(value["bytes"]) is int
            and value["bytes"]>0,"Missing proof hash/size")

def validate_group(package,manifest,expected,invocation):
    state=package.json("status.json")
    ids=[case["id"] for case in expected]
    require(invocation["status"]=="PASSED" and invocation["returncode"]==0,"Runner did not finish successfully")
    require(state["status"]=="PASSED" and state["scope"]=="partial_explicit_cases"
            and state["expected_cases"]==ids and state["expected_case_count"]==len(ids)
            and state["completed_cases"]==len(ids) and state["passed_cases"]==len(ids)
            and state["changed_canonical_sources"]==[] and set(state["cases"])==set(ids),
            "Group is not its exact complete planned scope")
    require(state["canonical_source_sha256"]==PINS
            and state["binary_sha256"]==manifest["binary_sha256"],"Group pins differ")
    require(state["jobs"]==1 and state["trim_first"] is True and state["solver_case_options"]==["--seed=1"]
            and state["lrat_checker_kind"]=="cake_lpr" and state["lrat_checker_options"]==CAKE_OPTIONS
            and state["lrat_acceptance_contract"]==
            {"returncode":0,"stdout_exact":CAKE_SUCCESS.decode(),"stderr_empty":True},
            "Wrong fixed group execution contract")
    command=invocation["command"]
    options,selected=invocation_options(command)
    require(selected==ids and invocation["expected_cases"]==ids,"Invocation cases differ")
    require(options["--trim-first"] is True and options["--jobs"]=="1"
            and options["--seed"]=="1" and options["--cake-heap-mib"]=="1024"
            and options["--cake-stack-mib"]=="128","Invocation options differ")
    output,source=PurePosixPath(options["--output"]),PurePosixPath(state["package"])
    require(output.is_absolute() and source.is_absolute() and ".." not in output.parts
            and ".." not in source.parts and options["--package"]==str(source),"Invalid package/output binding")
    tools=state["binary_paths"]
    require(set(tools)=={"cadical","drat_trim","lrat_check"},"Wrong executable inventory")
    for flag,tool in (("--cadical","cadical"),("--drat-trim","drat_trim"),("--lrat-check","lrat_check")):
        require(options[flag]==tools[tool]==str(source.parent/"tools"/tool),"Executable binding differs")
    require(state["proof_lock_path"]==options.get("--proof-lock",str(output/"proof-check.lock")),
            "Proof-lock contract differs")
    tail=("N10_CERTIFIED_PARTIAL=PASSED checked="+str(len(ids))).encode()
    require(package.data("RUN_STDOUT.log").splitlines()[-1]==tail,"Runner completion line differs")
    require([step["name"] for step in state["controls"]]==[row[0] for row in CONTROLS],
            "Fourteen ordered controls are required")
    for name,contents in FIXTURES.items():
        require("controls/"+name in package.files,"A regression fixture was excluded")
        package.match("controls/"+name,hashlib.sha256(contents).hexdigest(),len(contents))
    for step,(name,tool,args,code,marker,cake) in zip(state["controls"],CONTROLS):
        argv=[tools[tool]]+(CAKE_OPTIONS if tool=="lrat_check" else [])
        argv += [arg if arg.startswith("-") else str(output/"controls"/arg) for arg in args]
        require(step["command"]==argv,"Changed control command: "+name)
        check_log(package,step,"controls",code,marker,cake)
    records=[]
    for case in expected:
        key=case["id"]
        item=package.json(key+"/result.json")
        require(item==state["cases"][key] and item["status"]=="PASSED"
                and (item["id"],item["branch"],item["name"])==(key,case["branch"],case["name"]),
                "Case identity/result differs")
        require((item["cnf_sha256"],item["cnf_bytes"])==(case["cnf_sha256"],case["cnf_bytes"]),
                "Canonical CNF pin differs")
        cnf_rel,cnf=key+"/instance.cnf",str(output/key/"instance.cnf")
        require(cnf_rel in package.files,"Canonical CNF was not included")
        package.match(cnf_rel,case["cnf_sha256"],case["cnf_bytes"])
        steps=item["steps"]
        require([step["name"] for step in steps]==[row[0] for row in STAGES],"Five ordered stages are required")
        workspace=safe_path(item["proof_workspace"])
        require(workspace.startswith(key+"/"),"Proof workspace belongs to another case")
        raw=str(output/workspace/"proof.drat")
        core,lrat=str(output/workspace/"core.drat"),str(output/workspace/"proof.lrat")
        argv=[
          [command[0],"-I","-B",str(source/"generate_erdos506_n10_max5_circle_cnf.py"),cnf,
           "--ordinary-pair",case["branch"],*case["extra"]],
          [tools["cadical"],cnf,raw,"--seed=1"],
          [tools["drat_trim"],cnf,raw,"-l",core,"-C"],
          [tools["drat_trim"],cnf,core,"-L",lrat],
          [tools["lrat_check"],*CAKE_OPTIONS,cnf,lrat]]
        for step,wanted,(_,code,marker,cake) in zip(steps,argv,STAGES):
            require(step["command"]==wanted,"Case proof command chain differs: "+key)
            check_log(package,step,key,code,marker,cake)
        for field in ("drat","core_drat","lrat"):
            proof_metadata(item[field])
        require(item["drat"]["retention"].startswith("verified then removed")
                and item["core_drat"]["retention"]=="checked again and converted to LRAT before removal"
                and item["proof_workspace_retention"]=="removed only after all required proof checks passed"
                and item["regeneration_case_argument"]==key,"Proof retention/scope differs")
        proof=item["lrat"]
        require(valid_hash(proof["compressed_sha256"]) and type(proof["compressed_bytes"]) is int
                and proof["compressed_bytes"]>0,"Missing compressed LRAT metadata")
        if proof["path"] is not None:
            require(proof["path"]==key+"/proof.lrat.gz","Wrong retained LRAT path")
            package.match(proof["path"],proof["compressed_sha256"],proof["compressed_bytes"])
            if proof["path"] in package.files:
                with package.archive.open(package.prefix+proof["path"]) as compressed:
                    with gzip.GzipFile(fileobj=compressed) as decoded:
                        require(stream_digest(decoded)==(proof["sha256"],proof["bytes"]),"Decoded sample LRAT differs")
        else:
            require(proof["retention"].startswith("verified then removed"),"Missing LRAT lacks removal record")
        records.append({"id":key,"branch":case["branch"],"group":package.group,
                        "cnf_sha256":case["cnf_sha256"],"cnf_bytes":case["cnf_bytes"],
                        "result_sha256":package.files[key+"/result.json"]["sha256"],"result":item})
    return records

def main():
    require(not sys.flags.optimize,"Run without Python optimization")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest",type=Path,required=True)
    parser.add_argument("--archives",type=Path,required=True)
    parser.add_argument("--bundle-sha256",required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    require(not args.output.exists(),"--output must be new")
    require(valid_hash(args.bundle_sha256),"Invalid external bundle hash")
    manifest=load_json(args.manifest.read_bytes())
    require(manifest["schema"]=="erdos506-n10-ci-plan-v1" and manifest["groups"]==12
            and manifest["archive_sha256"]==ARCHIVE_SHA and manifest["canonical_source_sha256"]==PINS,
            "Wrong preparation manifest")
    require(re.fullmatch(r"[0-9a-f]{40}",manifest["source_commit"]) is not None
            and str(manifest["run_id"]).isdigit() and int(manifest["prepare_run_attempt"])>0,"Invalid run identity")
    for filename,field in (("run_n10_certified.py","runner_source_sha256"),("n10_ci.py","ci_source_sha256")):
        require(digest(HERE/filename)==manifest[field],"Changed CI/runner source")
    require({key:value["commit"] for key,value in manifest["tool_sources"].items()}==TOOL_COMMITS,
            "Changed native source commits")
    require(set(manifest["binary_sha256"])=={"cadical","drat_trim","lrat_check"},"Wrong binary manifest")
    for key,expected_hash in manifest["binary_sha256"].items():
        require(valid_hash(expected_hash) and digest(args.manifest.parent/"tools"/key)==expected_hash,
                "Changed prepared executable: "+key)
    canonical=canonical_inventory(args.manifest.parent/"package")
    plan=manifest["cases"]
    require(len(plan)==122 and len({case["id"] for case in plan})==122
            and {case["id"] for case in plan}==set(canonical),"Plan is not canonical 122")
    groups={group:[] for group in range(12)}
    for case in plan:
        require((case["branch"],case["name"],case["extra"])==canonical[case["id"]],"Changed case arguments")
        require(type(case["group"]) is int and case["group"] in groups and valid_hash(case["cnf_sha256"])
                and type(case["cnf_bytes"]) is int and case["cnf_bytes"]>0,"Invalid case metadata")
        groups[case["group"]].append(case)
    require(all(10<=len(cases)<=11 for cases in groups.values()),"Wrong group partition")
    selected,attempts,seen={},{},{}
    attempts=[]
    archives=sorted(args.archives.rglob("group-*.zip"))
    require(archives,"No group ZIPs downloaded")
    for path in archives:
        archive_hash=digest(path)
        with zipfile.ZipFile(path) as archive:
            package=Package(archive,path)
            row={"archive":str(path.relative_to(args.archives)),"sha256":archive_hash,
                 "group":package.group,"included_files":len(package.files),"excluded_files":len(package.excluded)}
            if "RUN_INVOCATION.json" not in package.files:
                row.update(status="INCOMPLETE",reason="No completed invocation record")
                attempts.append(row)
                continue
            invocation=package.json("RUN_INVOCATION.json")
            require(invocation["group"]==package.group and invocation["source_commit"]==manifest["source_commit"]
                    and str(invocation["run_id"])==str(manifest["run_id"])
                    and invocation["bundle_sha256"]==args.bundle_sha256
                    and invocation["runner_source_sha256"]==manifest["runner_source_sha256"],
                    "Cross-run, cross-source or cross-bundle group")
            attempt=int(invocation["run_attempt"])
            require(attempt>=int(manifest["prepare_run_attempt"]),"Invalid retry attempt")
            identity=(package.group,attempt)
            if identity in seen:
                require(seen[identity]==archive_hash,"Conflicting duplicate attempt archives")
                continue
            seen[identity]=archive_hash
            row.update(run_attempt=attempt,status=invocation["status"],returncode=invocation.get("returncode"))
            if invocation["status"]=="PASSED":
                records=validate_group(package,manifest,groups[package.group],invocation)
                row["authenticated_case_count"]=len(records)
                for record in records:
                    record.update(source_archive=row["archive"],source_archive_sha256=archive_hash,run_attempt=attempt)
                if package.group not in selected or attempt>selected[package.group][0]:
                    selected[package.group]=(attempt,records,row)
            else:
                require(invocation["status"] in {"FAILED","RUNNING","INTERRUPTED","SUPERSEDED"},
                        "Unknown historical invocation status")
                if "status.json" in package.files:
                    row["original_runner_status"]=package.json("status.json").get("status")
            attempts.append(row)
    require(set(selected)==set(groups),"At least one group has no complete valid attempt")
    records=[record for group in range(12) for record in selected[group][1]]
    require(len(records)==len({record["id"] for record in records})==122
            and {record["id"] for record in records}==set(canonical),"Incomplete unique union")
    require(sum(record["branch"]=="AA" for record in records)==61
            and sum(record["branch"]=="AB" for record in records)==61,"Wrong branch counts")
    report={
      "schema":"erdos506-n10-ci-certified-union-v1","status":"PASSED",
      "created_utc":dt.datetime.now(dt.timezone.utc).isoformat(),
      "source_commit":manifest["source_commit"],"run_id":str(manifest["run_id"]),
      "bundle_sha256":args.bundle_sha256,"manifest_sha256":digest(args.manifest),
      "aggregator_source_sha256":digest(Path(__file__)),
      "canonical_source_sha256":PINS,"binary_sha256":manifest["binary_sha256"],
      "completed_count":122,"AA_count":61,"AB_count":61,
      "selected_groups":[selected[group][2] for group in range(12)],"attempts":attempts,"cases":records,
      "scope":"Fresh canonical n=10 CNFs with native UNSAT, two DRAT stages and CakeML LRAT acceptance.",
      "limits":["The aggregator authenticates coverage and execution evidence; it is not a proof checker.",
                "Excluded or removed large proofs are identified by hashes, not distributed certificates.",
                "The geometric translation and completeness arguments remain separate reviewed obligations.",
                manifest["formal_boundary"]]}
    args.output.mkdir(parents=True)
    (args.output/"RESULTS.json").write_text(json.dumps(report,indent=2)+"\n")
    report_text=(
      "# Fresh n=10 CI certificate audit\n\n"
      "**PASSED: 122 unique canonical cases, 61 AA and 61 AB.**\n\n"
      "Every selected case has a regenerated canonical CNF, native UNSAT, successful DRAT core validation, "
      "successful DRAT-to-LRAT validation, and exact CakeML acceptance with empty stderr. All fourteen "
      "controls passed in every selected group. Source, binary, command, log, CNF and packaged-file "
      "identities were independently checked.\n\n"
      "Source commit: "+manifest["source_commit"]+".\n\nWorkflow run: "+str(manifest["run_id"])+".\n\n"
      "Bundle SHA-256: "+args.bundle_sha256+".\n\n"
      "RESULTS.json records all indexed attempt histories and the highest fully validated successful "
      "attempt selected per group. Failed and incomplete attempts retain their actual status. "
      "Large excluded or removed proofs are not distributed; included compressed samples were also "
      "checked against their decoded hashes and sizes.\n\n"
      "This validates the finite CNF evidence layer. It does not formalize the geometric translation "
      "or the entire theorem in Lean. The released CakeML assembly was assembled from its pinned "
      "distribution; the upstream HOL4/CakeML development was not rebuilt here.\n")
    (args.output/"REPORT.md").write_text(report_text)
    checksums="\n".join(digest(path)+"  "+path.name for path in sorted(args.output.iterdir()) if path.is_file())
    (args.output/"SHA256SUMS").write_text(checksums+"\n")
    print("N10_CI_AGGREGATE=PASSED checked=122 AA=61 AB=61")
    return 0

if __name__=="__main__":
    raise SystemExit(main())
