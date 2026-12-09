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
test "$(shasum -a 256 "$src/ArbitraryAffineSpec.lean" | cut -d ' ' -f1)" = f97230646cb46289f91e7811f92fa31715eb7b8e428ba146d1e5960ecaa0f964
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
modules=(PrimeAffineSpec PrimeAffineGeometry ArbitraryAffineSpec ArbitraryAffineWindows
  ArbitraryAffineOneLetter ArbitraryAffineWindowCount ArbitraryAffineMatched
  ArbitraryAffineRestrictions CountingEnergy ArbitraryAffineMinorBound ArbitraryAffineInformation
  ArbitraryAffineMatchedBranch ArbitraryAffineSquareArithmetic ArbitraryAffineRectangular
  ArbitraryAffineConditional MaximalMinors ArbitraryAffineSmallMinor ArbitraryAffineProof)
for module in "${modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" | tee "$build/$module.log"
done
for theorem in square_bound rectangular_bound; do
  grep -Fx "'ArbitraryAffine.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/ArbitraryAffineProof.log" >/dev/null
done
printf '%s\n' 'Axiom allowlist passed for both theorems'
for module in "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import ArbitraryAffineProof
#print ArbitraryAffine.NativeDistinguishable
#print ArbitraryAffine.Preserves
#print ArbitraryAffine.K
#print ArbitraryAffine.squareStatement
#print ArbitraryAffine.rectangularStatement
#check ArbitraryAffine.square_bound
#check ArbitraryAffine.rectangular_bound
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 3 ]]; then
  cp "$build/CLAIM.txt" "$3"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claims generated from the rebuilt proofs'
