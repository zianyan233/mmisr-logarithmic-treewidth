#!/usr/bin/env bash
# Run from the project root after fetching the pinned dependencies.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/.."

(
    cd lean
    timeout 1800 lake build MaxMinReconfiguration
    # Invoke the audit file separately. This remains a live check on a warm build.
    timeout 1800 lake env lean MMChecks.lean | cmp - ../verification/probes.txt
)
echo "Lean build and 64 axiom reports: PASS"

cd verification
python3 -B exhaustive.py | cmp - exhaustive.json
echo "TAR reference solver: PASS"
for name in adaptive_exact relay_exact require_cut sharp_exact; do
    python3 -B "$name.py" | cmp - "$name.log"
    echo "$name: PASS"
done
