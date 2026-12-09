#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(shasum -a 256 "$src/OneCoordinateSpec.lean" | cut -d ' ' -f1)" = 159c1a6030a1236bfa2f530d6ee2a3b650abaf979990ff594970a7f47c65b544
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
modules=(OneCoordinateSpec ScopeReplay OneCoordinateCircle OneCoordinateBoxes OneCoordinateAnchors OneCoordinateLower OneCoordinateProof)
for module in "${modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" | tee "$build/$module.log"
done
grep -Fx "'OneCoordinate.statement_proof' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/OneCoordinateProof.log" >/dev/null
printf '%s\n' 'Axiom allowlist passed'
for module in "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import OneCoordinateProof
#print OneCoordinate.Word
#print OneCoordinate.Distinguishable
#print OneCoordinate.StrictChart
#print OneCoordinate.statement
#check OneCoordinate.statement_proof
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 3 ]]; then
  cp "$build/CLAIM.txt" "$3"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from the rebuilt proof'
