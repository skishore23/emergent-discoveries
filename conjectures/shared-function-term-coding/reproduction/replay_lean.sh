#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd "$(dirname "$0")" && pwd)"
lake_project="$(cd "$1" && pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT

cd "$lake_project"
[[ "$(lake env lean --short-version)" == 4.30.0 ]]
mathlib="$(git -C .lake/packages/mathlib rev-parse HEAD)"
[[ "$mathlib" == c5ea00351c28e24afc9f0f84379aa41082b1188f ]]
printf 'Lean %s; Mathlib %s\n' "$(lake env lean --short-version)" "$mathlib"
shasum -a 256 "$source_dir/RelaySpec.lean" "$source_dir/RelayProof.lean" | sed 's@  .*/@  @'

export LEAN_PATH="$build_dir"
for module in RelaySpec RelayProof; do
  lake env lean -j 1 -DwarningAsError=true --root="$source_dir" \
    -o "$build_dir/$module.olean" "$source_dir/$module.lean" | tee "$build_dir/$module.log"
  lake env leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
grep -Fx "'SharedRelay.reciprocalSingletonRecovery' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "$build_dir/RelayProof.log" >/dev/null
printf 'Axiom allowlist passed\n'
