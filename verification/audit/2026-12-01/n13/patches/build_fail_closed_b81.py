#!/usr/bin/env python3
"""Wrap authenticated original B81 terminal sources with strict input checks.

No search function is changed. --b81-root is the prepared fresh/B81 directory
from the companion full replay setup. Generated copies are kept separate.
"""
import argparse
import difflib
import hashlib
import json
import shutil
import subprocess
from pathlib import Path

if not __debug__:
    raise SystemExit('Optimized Python execution is unsupported')

EXPECTED = {
    "dynamic": "5a6bb9c0cc41a35a77e02f6f9c06c3d0e59fdeac70b9ccc8d6e50cad4b7fd8c9",
    "k11_128": "dc23b9c2a16d633f79ec03a625d4fe92129425fd98f9a9ded5a207048ff3e9c0",
    "k12_64": "f05cca68284cffe7ff3ac16d477499e70db088a99cd548cbe585b5a734f1c66b",
    "k13": "7142dcc53891dc23dd310e6bd8dc657ade02331298bc1a354ceb7462aa504ee2",
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--b81-root", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--compile", action="store_true")
    args = parser.parse_args()
    root = args.b81_root.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    header = Path(__file__).resolve().with_name("b81_input_checks.hpp")
    shutil.copyfile(header, output / header.name)
    sources = [
        ("dynamic", root / "lower/verify_B81_fixed_five_line21_dynamic.cpp", "c++17", False),
        ("k11_128", next((root / "nested").rglob("verify_B81_fixed_five_line21_128.cpp")), "c++17", False),
        ("k12_64", next((root / "nested").rglob("verify_B81_fixed_five_line21.cpp")), "c++20", False),
        ("k13", next((root / "nested").rglob("verify_k13_corrected.cpp")), "c++20", True),
    ]
    manifest = []
    patches = []
    for name, source, standard, fixed in sources:
        if digest(source) != EXPECTED[name]:
            raise SystemExit(f"Authenticated original source hash mismatch: {source}")
        original = source.read_text()
        marker = "int main(int ac,char**av)"
        if original.count(marker) != 1:
            raise SystemExit(f"Unexpected main definition in {source}")
        wrapped = '#include "b81_input_checks.hpp"\n' + original.replace(
            marker, "int erdos506_original_main(int ac,char**av)", 1
        )
        wrapped += "\nint main(int argc, char** argv) {\n    try {\n"
        wrapped += f"        const auto count = erdos506_audit::validate(argc, argv, {str(fixed).lower()});\n"
        wrapped += '        std::cerr << "INPUT_VALIDATION=PASSED systems=" << count << "\\n";\n'
        wrapped += "        std::ostringstream captured;\n"
        wrapped += "        auto* previous = std::cout.rdbuf(captured.rdbuf());\n"
        wrapped += "        int code;\n"
        wrapped += "        try { code = erdos506_original_main(argc, argv); }\n"
        wrapped += "        catch (...) { std::cout.rdbuf(previous); throw; }\n"
        wrapped += "        std::cout.rdbuf(previous);\n"
        offset = 3 if fixed else 6
        b5 = "13" if fixed else "std::stoi(argv[3])"
        wrapped += f"        erdos506_audit::validate_output(captured.str(), code, count, argv[{offset}], {b5}, {str(name == 'dynamic').lower()}, {str(name == 'k11_128').lower()});\n"
        wrapped += '        std::cerr << "OUTPUT_VALIDATION=PASSED systems=" << count << "\\n";\n'
        wrapped += "        std::cout << captured.str();\n        std::cout.flush();\n"
        wrapped += '        if (!std::cout.good()) throw std::runtime_error("terminal stdout write failure");\n'
        wrapped += "        return code;\n"
        wrapped += "    } catch (const std::exception& error) {\n"
        wrapped += '        std::cerr << "INPUT_OR_OUTPUT_VALIDATION=FAILED " << error.what() << "\\n";\n'
        wrapped += "        return 65;\n    }\n}\n"
        target = output / f"{name}.cpp"
        target.write_text(wrapped)
        record = {
            "name": name,
            "original": str(source),
            "original_sha256": digest(source),
            "expected_original_sha256": EXPECTED[name],
            "original_hash_authenticated": True,
            "patched": str(target),
            "patched_sha256": digest(target),
            "standard": standard,
            "search_logic_unchanged": True,
            "header_sha256": digest(header),
        }
        patches.extend(difflib.unified_diff(original.splitlines(True), wrapped.splitlines(True),
                                          fromfile=f"original/{name}.cpp", tofile=f"checked/{name}.cpp"))
        if args.compile:
            command = ["g++", "-O3", "-std=" + standard, str(target), "-o", str(output / name)]
            with (output / f"compile-{name}.log").open("w") as stream:
                completed = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
            record["compile_command"] = command
            record["compile_returncode"] = completed.returncode
            if completed.returncode:
                raise SystemExit(f"Compilation failed: {name}")
        manifest.append(record)
    (output / "input-validation.patch").write_text("".join(patches))
    (output / "source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("B81_FAIL_CLOSED_SOURCES=GENERATED count=4")


if __name__ == "__main__":
    main()
