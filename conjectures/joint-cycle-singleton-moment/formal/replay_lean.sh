#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
build="$(mktemp -d)"
export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(shasum -a 256 "$src/JointCycleSpec.lean" | cut -d ' ' -f1)" = 91628cb55c5d953ac1b189afa39b7263f316b05d2d5eca0c0b2454d6e57d1716
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
modules=(Spec Field Affine Branches Good Identity GoodCount Weights LinearWeights Hyperplane ParameterCount Polynomial Multiplier MixedCount Moment BranchMass Partition GoodAggregate GoodArithmetic BranchAggregate Native)
for suffix in "${modules[@]}"; do
  module="JointCycle$suffix"
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" | tee "$build/$module.log"
done
grep -Fx "'JointCycle.statement_proof' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/JointCycleNative.log" >/dev/null
printf '%s\n' 'Axiom allowlist passed'
for suffix in "${modules[@]}"; do
  module="JointCycle$suffix"
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import JointCycleNative
#print JointCycle.localTable
#print JointCycle.output
#print JointCycle.singletonDeficit
#print JointCycle.secondMoment
#print JointCycle.statement
#check JointCycle.statement_proof
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 3 ]]; then
  cp "$build/CLAIM.txt" "$3"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from the rebuilt proof'
