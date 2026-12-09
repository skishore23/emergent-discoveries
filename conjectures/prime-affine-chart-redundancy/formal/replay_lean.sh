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
test "$(shasum -a 256 "$src/PrimeAffineSpec.lean" | cut -d ' ' -f1)" = eb7bfe780a34fd2cb24e8783e8e818103177a464e121c85c425f345bbbc08b98
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
modules=(PrimeAffineSpec ScopeReplay PrimeAffineGeometry PrimeAffineReduction PrimeAffineGreedy PrimeAffineSigned PrimeAffineRounds PrimeAffineRelations PrimeAffineRank PrimeAffineLift PrimeAffineMatrix PrimeAffineProof)
for module in "${modules[@]}"; do
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" | tee "$build/$module.log"
done
for theorem in affine_width_bound matrix_bound; do
  grep -Fx "'PrimeAffine.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/PrimeAffineProof.log" >/dev/null
done
printf '%s\n' 'Axiom allowlist passed for both theorems'
for module in "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import PrimeAffineProof
#print PrimeAffine.NativeDistinguishable
#print PrimeAffine.Preserves
#print PrimeAffine.statement
#print PrimeAffine.matrixStatement
#check PrimeAffine.affine_width_bound
#check PrimeAffine.matrix_bound
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 3 ]]; then
  cp "$build/CLAIM.txt" "$3"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claims generated from the rebuilt proofs'
