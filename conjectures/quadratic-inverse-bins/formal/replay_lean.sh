#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
affine="$(cd "$3" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(shasum -a 256 "$src/QuadraticInverseSpec.lean" | cut -d ' ' -f1)" = b587076fede4f288f5595ba127827c8fd08799745c01847cee4317b9ff6fd5f7
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
affine_modules=(PrimeAffineSpec PrimeAffineGeometry ArbitraryAffineSpec ArbitraryAffineWindows
  ArbitraryAffineOneLetter ArbitraryAffineWindowCount ArbitraryAffineMatched
  ArbitraryAffineRestrictions CountingEnergy ArbitraryAffineMinorBound ArbitraryAffineInformation
  ArbitraryAffineMatchedBranch ArbitraryAffineSquareArithmetic ArbitraryAffineRectangular
  ArbitraryAffineConditional MaximalMinors ArbitraryAffineSmallMinor ArbitraryAffineProof)
modules=(QuadraticInverseSpec QuadraticInverseRank QuadraticInversePencil QuadraticInverseCounting
  QuadraticInverseSelection QuadraticInverseAffineSlice QuadraticWindowCount QuadraticWindowBias
  QuadraticSmoothing QuadraticRankCount QuadraticRankDefect QuadraticNoise NativeCoordinates
  FrozenNativeChart AffineInverseTransport QuadraticInverseAffineClass QuadraticInverseFullGap
  QuadraticRate QuadraticTransportRate QuadraticNumeric QuadraticInverseBudget QuadraticInverseProof)
for module in "${affine_modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$affine" -o "$build/$module.olean" "$affine/$module.lean"
done
for module in "${modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" | tee "$build/$module.log"
done
grep -Fx "'QuadraticInverse.quadratic_inverse_bound' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/QuadraticInverseProof.log" >/dev/null
printf '%s\n' 'Axiom allowlist passed'
for module in "${affine_modules[@]}" "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import QuadraticInverseProof
#print ArbitraryAffine.NativeDistinguishable
#print QuadraticInverse.position
#print QuadraticInverse.Preserves
#print QuadraticInverse.HasQuadraticInverse
#print QuadraticInverse.statement
#check QuadraticInverse.quadratic_inverse_bound
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 4 ]]; then
  cp "$build/CLAIM.txt" "$4"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from the rebuilt proof'
