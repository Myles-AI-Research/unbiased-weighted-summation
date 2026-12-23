#!/usr/bin/env bash
# Run from the root. Either use lake env or provide an equivalent pinned LEAN_PATH.
set -euo pipefail
export LEAN_NUM_THREADS=2
lean --version
: "${LEAN_PATH:?Use lake env bash check_lean.sh or specify the pinned dependency path}"
out="$(mktemp -d)"
echo "Building in $out"
export LEAN_PATH="$out:$LEAN_PATH"
checker="$(lean --print-prefix)/bin/leanchecker"
for key in Four Proof Phases Trace Upper Sharp; do
  echo "Checking $key.lean"
  lean -j2 -o "$out/$key.olean" "$key.lean"
  "$checker" -v "$key"
done
echo 'Six modules compiled and replayed.'
