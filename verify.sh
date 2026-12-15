#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake_cmd=(lake)
if [ -n "${UCVRP_PACKAGES:-}" ]; then
  printf '%s\n' 'Using local Lake dependency paths for the pinned packages.'
  lake_cmd+=("--packages=$UCVRP_PACKAGES")
fi
"${lake_cmd[@]}" env lean --version
if grep -nE '(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|constant|unsafe|native_decide|implemented_by|opaque)([^[:alnum:]_]|$)' UCVRP.lean UCVRP/*.lean; then
  echo 'Disallowed declaration or proof shortcut found.' >&2
  exit 1
else
  test "$?" -eq 1
fi
echo 'Source scan passed.'
"${lake_cmd[@]}" build UCVRP
"${lake_cmd[@]}" env lean -DwarningAsError=true Audit.lean
echo 'Build and axiom audit passed.'
