#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
build="$(mktemp -d)"
export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(shasum -a 256 "$src/SemilinearSquareSpec.lean" | cut -d ' ' -f1)" = d711ebc761de17aacb649cd70ae480c2627728e97e12e0aaf99027c341b2b40e
printf '%s\n' 'Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
modules=(Spec Field Combinatorics Relatives Translations Arithmetic Collisions Variance IncidenceMoments Budget Buckets Coverage)
for suffix in "${modules[@]}"; do
  module="SemilinearSquare$suffix"
  lean -j 1 -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" | tee "$build/$module.log"
done
grep -Fx "'SemilinearSquare.statement_proof' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/SemilinearSquareCoverage.log" >/dev/null
printf '%s\n' 'Axiom allowlist passed'
for suffix in "${modules[@]}"; do
  module="SemilinearSquare$suffix"
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
cat > "$build/ClaimSource.lean" <<'LEAN'
import SemilinearSquareCoverage
#print SemilinearSquare.localTable
#print SemilinearSquare.output
#print SemilinearSquare.deficit
#print SemilinearSquare.statement
#check SemilinearSquare.statement_proof
LEAN
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 3 ]]; then
  cp "$build/CLAIM.txt" "$3"
elif [[ -f "$src/CLAIM.txt" ]]; then
  diff -u "$src/CLAIM.txt" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from the rebuilt proof'
