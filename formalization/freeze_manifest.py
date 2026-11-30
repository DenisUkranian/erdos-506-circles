#!/usr/bin/env python3
"""Deliberately refresh source hashes after reviewing a project-source change.

This maintainer command never changes the frozen upstream proof provenance.
It is not part of verification and must not be called automatically by CI.
"""
from __future__ import annotations

import argparse
import json

from verify import (ROOT, sha256, source_inputs, verify_pin_files,
                    verify_provenance, verify_source_closure)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", required=True,
                        help="Replace SOURCE_MANIFEST.json with the reviewed current hashes")
    parser.parse_args()
    verify_pin_files(ROOT)
    provenance = verify_provenance(ROOT)
    closure = verify_source_closure(ROOT)
    manifest = {
        "schema": 1,
        "description": "Exact proof-source, pin, provenance, license, and verifier inputs.",
        "upstream_commit": provenance["commit"],
        "project_modules": closure["project_modules"],
        "files": [{"path": relative, "bytes": (ROOT / relative).stat().st_size,
                   "sha256": sha256(ROOT / relative)} for relative in source_inputs(ROOT)],
    }
    destination = ROOT / "SOURCE_MANIFEST.json"
    destination.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Recorded {len(manifest['files'])} inputs; SHA256 {sha256(destination)}")


if __name__ == "__main__":
    main()
