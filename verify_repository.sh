#!/usr/bin/env bash
set -euo pipefail
caller_dir="$(pwd -P)"
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

absolute_caller_path() {
  python3 - "$caller_dir" "$1" <<'PY'
from pathlib import Path
import sys

path = Path(sys.argv[2])
if not path.is_absolute():
    path = Path(sys.argv[1]) / path
try:
    print(path.resolve())
except (OSError, RuntimeError) as error:
    raise SystemExit(f'Cannot resolve path {sys.argv[2]!r}: {error}')
PY
}

mode=quick
full_args=()
source_given=0
work_dir_given=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --full) mode=full; shift ;;
    --lean-source|--lean-work-dir)
      if [ "$#" -lt 2 ] || [ -z "$2" ] || [[ "$2" == --* ]]; then
        echo "Missing or empty path value for $1" >&2
        exit 2
      fi
      resolved_path="$(absolute_caller_path "$2")" || exit 2
      full_args+=("$1" "$resolved_path")
      if [ "$1" = --lean-source ]; then source_given=1; else work_dir_given=1; fi
      shift 2 ;;
    *) echo "Usage: bash verify_repository.sh [--full [--lean-source PATH] [--lean-work-dir PATH]]" >&2; exit 2 ;;
  esac
done
if [ "$mode" = quick ] && [ "${#full_args[@]}" -gt 0 ]; then
  echo "Lean options require --full." >&2
  exit 2
fi

if [ "$mode" = full ]; then
  # The archive dispatcher runs in a temporary directory. Resolve only the
  # environment fallbacks it will actually use before changing to that directory.
  if [ "$source_given" -eq 0 ]; then
    if [ -z "${ERDOS506_LEAN_SOURCE:-}" ]; then
      echo "Full replay requires --lean-source PATH or nonempty ERDOS506_LEAN_SOURCE." >&2
      exit 2
    fi
    resolved_path="$(absolute_caller_path "$ERDOS506_LEAN_SOURCE")" || exit 2
    export ERDOS506_LEAN_SOURCE="$resolved_path"
  fi
  if [ "$work_dir_given" -eq 0 ] && [ "${ERDOS506_LEAN_WORK_DIR+x}" = x ]; then
    if [ -z "$ERDOS506_LEAN_WORK_DIR" ]; then
      echo "ERDOS506_LEAN_WORK_DIR must not be empty when used as a fallback." >&2
      exit 2
    fi
    resolved_path="$(absolute_caller_path "$ERDOS506_LEAN_WORK_DIR")" || exit 2
    export ERDOS506_LEAN_WORK_DIR="$resolved_path"
  fi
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
