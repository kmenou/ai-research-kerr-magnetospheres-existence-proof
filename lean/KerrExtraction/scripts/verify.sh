#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export MATHLIB_NO_CACHE_ON_UPDATE=1

lean --version
if [[ "${1:-}" == --cache ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' KerrExtraction/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
elif [[ -n "${1:-}" ]]; then
  echo 'Usage: bash scripts/verify.sh [--cache]' >&2
  exit 2
fi
lake build
lake env lean -DwarningAsError=true Statements.lean
lake env lean -DwarningAsError=true --run Replay.lean

