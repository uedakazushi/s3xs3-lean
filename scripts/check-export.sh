#!/usr/bin/env bash
# Optional cross-check after finish. The exports are disposable Lake artifacts.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$PWD/.lake/check-export
mkdir -p "$out/S3xS3"
export LEAN_ABORT_ON_PANIC=1
core_env() { bash scripts/cloud.sh core env "$@"; }
bridge_env() { bash scripts/cloud.sh bridge env "$@"; }

# As in the pinned toolchain's Lake/CLI/Check.lean, include kernel primitives
# and the permitted axioms in both exports, even if absent from the statement.
fixed=(propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
       Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
       Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
       Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
       semiOutParam outParam)

# Re-elaborate the original mathlib-only file under its original module name.
cp S3xS3/Statement.lean "$out/S3xS3/Statement.lean"
(
  cd "$out"
  echo '4385fe67650eec53cecafb6d1428cf842945ce95c2273ed76691b9b4d5077874  S3xS3/Statement.lean' | sha256sum -c -
)
core_env bash -euc '
  cd "$1"
  shift
  lean -o S3xS3/Statement.olean S3xS3/Statement.lean
  LEAN_PATH="$PWD:$LEAN_PATH" leanexport S3xS3.Statement -- S3xS3.Target "$@" > statement.jsonl
' _ "$out" "${fixed[@]}"

# Keep wrapper messages separate from the raw exports.
prefix=()
if [[ -r /proc/sys/vm/max_map_count ]] && (( $(< /proc/sys/vm/max_map_count) < 80000 )); then
  prefix=(python3 ../scripts/lean_oleans.py)
fi
bridge_env "${prefix[@]}" bash -euc '
  out=$1
  shift
  leanexport Final -- S3xS3.exists_k_trivial "$@" > "$out/proof.jsonl"
' _ "$out" "${fixed[@]}"

core_env lean --run scripts/compare-export.lean.in "$out/statement.jsonl" "$out/proof.jsonl"
core_env leanchecker --from-export "$out/proof.jsonl"
core_env lean4lean --import "$out/proof.jsonl"
