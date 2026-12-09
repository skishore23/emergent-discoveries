#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT

export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
printf 'Lean %s; Mathlib %s\n' "$(lean --short-version)" "$(git -C "$mathlib" rev-parse HEAD)"
test "$(shasum -a 256 "$source_dir/CycleCollisionSpec.lean" | cut -d ' ' -f 1)" = c77fd81aca8ce7a11c7a295d7cfad692fbb4ff16da9c59af6425e3487317b8b4


export LEAN_PATH="$build_dir:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then
    LEAN_PATH="$LEAN_PATH:$dependency"
  fi
done

modules=(CycleCollisionSpec CycleCollisionWalk CycleCollisionBlocks CycleCollisionAssignments CycleCollisionSpectral CycleCollisionArithmetic CycleCollisionProof)
for module in "${modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$source_dir" \
    -o "$build_dir/$module.olean" "$source_dir/$module.lean" |
    tee "$build_dir/$module.log"
done

grep -Fx "'CycleCollision.statement_proof' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "$build_dir/CycleCollisionProof.log" > /dev/null
printf '%s\n' 'Axiom allowlist passed'

for module in "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done

cat > "$build_dir/ClaimSource.lean" <<'LEAN'
import CycleCollisionProof
#print CycleCollision.collisionCount
#print CycleCollision.output
#print CycleCollision.statement
#check CycleCollision.statement_proof
LEAN
lean -j 1 -DwarningAsError=true "$build_dir/ClaimSource.lean" > "$build_dir/CLAIM.txt"
if [[ $# -ge 3 ]]; then
  cp "$build_dir/CLAIM.txt" "$3"
elif [[ -f "$source_dir/CLAIM.txt" ]]; then
  diff -u "$source_dir/CLAIM.txt" "$build_dir/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from the rebuilt proof'
