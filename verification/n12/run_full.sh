#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == "--regenerate" ]]; then
  shift
  exec python3 run_expensive.py "$@"
fi
exec python3 verify_quick.py "$@"
