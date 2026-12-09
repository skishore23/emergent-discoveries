#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
affine="$(cd "$3" && pwd)"
quadratic="$(cd "$4" && pwd)"
sparse="$(cd "$5" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
verify_spec() {
  test "$(shasum -a 256 "$1" | cut -d ' ' -f1)" = "$2"
}
verify_spec "$src/RelabeledInverseSpec.lean" 94e5f408a684f0745e90032386cd9cf060e781b5c4492a9cd96960dd0e63daf2
verify_spec "$src/RelabeledInversePentagonSpec.lean" 368d22e02c38b983eb1d5839da80adb5094536beee20af8bafca260059aa01be
verify_spec "$quadratic/QuadraticInverseSpec.lean" b587076fede4f288f5595ba127827c8fd08799745c01847cee4317b9ff6fd5f7
verify_spec "$sparse/SparseInverseSpec.lean" 49cacf69a90e235f184d7966fe3853b898e47da927a73ca0ed97787f0313a80b
printf '%s\n' 'Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then LEAN_PATH="$LEAN_PATH:$dependency"; fi
done
affine_modules=(PrimeAffineSpec PrimeAffineGeometry ArbitraryAffineSpec ArbitraryAffineWindows
  ArbitraryAffineOneLetter ArbitraryAffineWindowCount ArbitraryAffineMatched ArbitraryAffineRestrictions
  CountingEnergy ArbitraryAffineMinorBound MaximalMinors)
sparse_modules=(SparseInverseSpec SparseInverseScalarGeometry SparseInverseScalarLines SparseInverseScalar
  SparseInverseAligned SparseInverseHubs SparseInverseRules SparseInverseHubDegrees
  SparseInverseRuleCount WindowLoss ChartWindowLoss SparseInverseNumeric SparseInverseProof)
modules=(RelabeledInverseSpec RelabeledInversePentagonSpec RelabeledInversePentagonWindow
  RelabeledInversePentagonPivot RelabeledInversePentagonSlice RelabeledInversePentagonBudget
  RelabeledInversePentagonProof RelabeledInversePentagonAggregation)
mode="${7:-complete}"
case "$mode" in
  complete)
    modules+=(CommonRowThinning MatchingAverage PhysicalChordThinning AdaptiveChordThinning
      PhysicalStartAverage RelabeledInversePentagonCertified)
    ;;
  conditional) ;;
  *) printf '%s\n' 'Replay mode must be complete or conditional' >&2; exit 2 ;;
esac
compile() {
  local sources="$1"
  shift
  local module
  for module in "$@"; do
    lean -j 1 -DwarningAsError=true --root="$sources" -o "$build/$module.olean" "$sources/$module.lean" | tee "$build/$module.log"
  done
}
compile "$affine" "${affine_modules[@]}"
compile "$quadratic" QuadraticInverseSpec
compile "$sparse" "${sparse_modules[@]}"
compile "$src" "${modules[@]}"
grep -Fx "'RelabeledInverse.pentagon_unary_sum_of_commonChordLoss' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "$build/RelabeledInversePentagonProof.log" >/dev/null
printf '%s\n' 'Conditional pentagon theorem axiom allowlist passed'
if [[ "$mode" == complete ]]; then
  for theorem in pentagon_common_chord_loss pentagon_unary_sum pentagon_unary_sum_explicit; do
    grep -Fx "'RelabeledInverse.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" \
      "$build/RelabeledInversePentagonCertified.log" >/dev/null
  done
  printf '%s\n' 'Unconditional pentagon theorem axiom allowlist passed'
fi
for module in "${affine_modules[@]}" QuadraticInverseSpec "${sparse_modules[@]}" "${modules[@]}"; do
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
if [[ "$mode" == complete ]]; then
  cite=CLAIM.txt
  cat > "$build/ClaimSource.lean" <<'LEAN'
import RelabeledInversePentagonCertified
#print QuadraticInverse.Preserves
#print RelabeledInverse.HasUnarySumInverse
#print RelabeledInverse.pentagonUnarySumStatement
#check RelabeledInverse.pentagon_unary_sum
#check RelabeledInverse.pentagon_unary_sum_explicit
LEAN
else
  cite=CONDITIONAL-CLAIM.txt
  cat > "$build/ClaimSource.lean" <<'LEAN'
import RelabeledInversePentagonProof
#print RelabeledInverse.HasUnarySumInverse
#print RelabeledInverse.pentagonCommonChordLoss
#check RelabeledInverse.pentagon_unary_sum_of_commonChordLoss
LEAN
fi
lean -j 1 -DwarningAsError=true "$build/ClaimSource.lean" > "$build/CLAIM.txt"
if [[ $# -ge 6 && -n "$6" ]]; then
  cp "$build/CLAIM.txt" "$6"
elif [[ -f "$src/$cite" ]]; then
  diff -u "$src/$cite" "$build/CLAIM.txt"
fi
printf '%s\n' 'Formal claim generated from rebuilt source'
