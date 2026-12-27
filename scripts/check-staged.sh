#!/usr/bin/env bash
# Replay through the Clifford boundary theorem after finish.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1
bridge_env() { bash scripts/cloud.sh bridge env "$@"; }

bridge_env leanchecker --fresh -v Wikipedia.HomotopyGroupsOfSpheres.CliffordBoundarySpinorFiber
prefix=()
if [[ -r /proc/sys/vm/max_map_count ]] && (( $(< /proc/sys/vm/max_map_count) < 80000 )); then
  prefix=(python3 ../scripts/lean_oleans.py)
fi
bridge_env "${prefix[@]}" lean --run ../scripts/staged-replay.lean.in boundary
