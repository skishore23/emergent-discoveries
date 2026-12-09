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
test "$(shasum -a 256 "$src/SymmetricSquareSpec.lean" | cut -d ' ' -f1)" = 026853a2e40ee21d86e0909744926f8fb14579af2a53d39e234ee95be0800a3e
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
modules=(SymmetricSquareSpec FiniteDeficit SquareCounts OppositeCount SquareOrbits SymmetricSquareProof)
for module in "${modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import SymmetricSquareProof
#print axioms SymmetricSquare.symmetricSquare_deficit
#print SymmetricSquare.orderedOutput
#print SymmetricSquare.imageDeficit
#print SymmetricSquare.DeficitBound
#check SymmetricSquare.symmetricSquare_deficit
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
grep -Fx "'SymmetricSquare.symmetricSquare_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/CLAIM.txt"
for module in "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
if [[ $# -ge 3 ]]; then
  cp "$build/CLAIM.txt" "$3"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from the rebuilt proof'
