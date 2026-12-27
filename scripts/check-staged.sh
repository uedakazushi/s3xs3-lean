#!/usr/bin/env bash
# Supplementary replay of the entire private import graph after finish.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1
bridge_env() { bash scripts/cloud.sh bridge env "$@"; }

bridge_env leanchecker --fresh -v Wikipedia.HomotopyGroupsOfSpheres.CliffordBoundarySpinorFiber
prefix=()
if [[ -r /proc/sys/vm/max_map_count ]] && (( $(< /proc/sys/vm/max_map_count) < 80000 )); then
  prefix=(python3 ../scripts/lean_oleans.py)
fi
for part in spinor between commutator final; do
  bridge_env "${prefix[@]}" lean --run ../scripts/staged-replay.lean.in "$part"
done
