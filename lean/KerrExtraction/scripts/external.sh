#!/usr/bin/env bash
# Optional second check. Supply absolute paths to the two binaries listed in README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${LEAN4EXPORT:?Set LEAN4EXPORT to the Lean 4.24.0 lean4export binary}"
: "${NANODA:?Set NANODA to the nanoda_bin binary}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake build
work=$(mktemp -d)
trap 'rm -f "$work/roots.txt" "$work/terms.ndjson" "$work/check.txt"; rmdir "$work"' EXIT
lake env lean -DwarningAsError=true --run scripts/Names.lean > "$work/roots.txt"
mapfile -t roots < "$work/roots.txt"
[[ "${#roots[@]}" -gt 0 ]]
lake env "$LEAN4EXPORT" KerrExtraction -- "${roots[@]}" > "$work/terms.ndjson"
python3 scripts/coverage.py "$work/roots.txt" "$work/terms.ndjson"
"$NANODA" scripts/nanoda.json < "$work/terms.ndjson" | tee "$work/check.txt"
grep -Eq '^Checked [0-9]+ declarations with no errors$' "$work/check.txt"
echo "PASS    External type check"

