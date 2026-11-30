#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

mode=quick
full_args=()
while [ "$#" -gt 0 ]; do
  case "$1" in
    --full) mode=full; shift ;;
    --lean-source|--lean-work-dir)
      if [ "$#" -lt 2 ]; then echo "Missing value for $1" >&2; exit 2; fi
      full_args+=("$1" "$2"); shift 2 ;;
    *) echo "Usage: bash verify_repository.sh [--full [--lean-source PATH] [--lean-work-dir PATH]]" >&2; exit 2 ;;
  esac
done
if [ "$mode" = quick ] && [ "${#full_args[@]}" -gt 0 ]; then
  echo "Lean options require --full." >&2
  exit 2
fi

if [ ! -f verification/Erdos506.zip ]; then
  echo "Missing verification/Erdos506.zip." >&2
  echo "Download the corrected Erdos506.zip identified in verification/README.md and place it in verification/." >&2
  exit 2
fi

(cd verification && sha256sum -c Erdos506.zip.sha256)
audit_dir="$(mktemp -d "${TMPDIR:-/tmp}/erdos506-repository.XXXXXXXX")"
trap 'rm -rf "$audit_dir"' EXIT
unzip -q verification/Erdos506.zip -d "$audit_dir"
cd "$audit_dir/Erdos506"
python3 verify.py
python3 verify_v102.py
python3 verify_v103.py
if [ "$mode" = full ]; then
  python3 verify.py --full "${full_args[@]}"
  echo "ERDOS506_REPOSITORY_FULL=PASSED"
else
  echo "ERDOS506_REPOSITORY_QUICK=PASSED"
fi
