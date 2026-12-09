#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT

export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(shasum -a 256 "$source_dir/ProximalSpec.lean" | cut -d ' ' -f1)" = 6d0eea2f87dda2b1f3779ae7495baed4a8913ddb51dc48f3f306e07d392ea6ec
test "$(shasum -a 256 "$source_dir/BundleSpec.lean" | cut -d ' ' -f1)" = c343abb4290c94941a605cce86bf3e4f1f743471a336a97818f977e54dbf4e06

export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dependency in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dependency" ]]; then
    LEAN_PATH="$LEAN_PATH:$dependency"
  fi
done

cd "$source_dir"
replay() {
  local module="$1" theorem="$2"
  lean -j 1 -DwarningAsError=true -o "$build/${module}Spec.olean" "${module}Spec.lean"
  lean -j 1 -DwarningAsError=true -o "$build/${module}Proof.olean" "${module}Proof.lean" |
    tee "$build/axioms.log"
  test "$(cat "$build/axioms.log")" = "'TopologyChallenge.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
  leanchecker "${module}Spec"
  leanchecker "${module}Proof"
}

replay Proximal sparse_color_separation
replay Bundle period_doubling_winding_obstruction

cat > "$build/Claim.lean" <<'LEAN'
import ProximalProof
import BundleProof
#print TopologyChallenge.EscapingOverlap
#print TopologyChallenge.SeparationStatement
#check TopologyChallenge.sparse_color_separation
#print TopologyChallenge.PeriodDoublingRecurrence
#print TopologyChallenge.BoundedWindingDeviation
#print TopologyChallenge.BundleObstructionStatement
#check TopologyChallenge.period_doubling_winding_obstruction
LEAN
printf '%s\n' 'Separate kernel replay completed with Lean 4.36.0 and pinned Mathlib.'
lean -j 1 -DwarningAsError=true "$build/Claim.lean"
