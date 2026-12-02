#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
command -v lean >/dev/null || { echo 'Lean not installed; kernel replay NOT RUN.' >&2; exit 2; }
lean --version | tee lean-version.log
if ! grep -q 'version 4\.19\.0' lean-version.log; then
  echo 'Unexpected Lean version; replay refused.' >&2
  exit 3
fi
lean MMP001A.lean 2>&1 | tee lean-replay.log
if grep -E "sorryAx|uses 'sorry'|declaration uses sorry" lean-replay.log; then
  echo 'Proof-hole dependency or warning detected.' >&2
  exit 4
fi
python3 check_finite.py | tee finite-replay.json
printf '%s\n' 'Lean process succeeded; inspect printed axiom dependencies for unexpected axioms.'
