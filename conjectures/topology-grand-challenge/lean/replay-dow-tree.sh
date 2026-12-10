#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "$1" && pwd)"
lean_bin="$(cd "$2" && pwd)"
packages="${3:-$mathlib/.lake/packages}"
sibling_dir="${4:-}"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export PATH="$lean_bin:$PATH"
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for dep in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$dep" ]]; then LEAN_PATH="$LEAN_PATH:$dep"; fi
done
(
  cd "$source_dir"
  for pin in STATEMENT-SHA256SUMS *-STATEMENT-SHA256SUMS; do
    shasum -a 256 -c "$pin"
  done
)
modules=(
  BernerJuhaszSpec GameReductionSpec FirstStrategySpec FrechetBridgeSpec
  TreeRefinementSpec CutoffAmalgamationSpec BoundingScaleSpec ScaleDiagonalSpec DowTreeSpec
  GameReductionProof FirstStrategyProof FrechetBridgeProof
  TreeRefinementProof CutoffAmalgamationProof BoundingScaleProof ScaleDiagonalProof
  DowTreeBasic DowTreeCutoffs DowTreeLimits DowTreeProof
)
if [[ -n "$sibling_dir" ]]; then
  sibling_dir="$(cd "$sibling_dir" && pwd)"
  (cd "$sibling_dir" && shasum -a 256 -c STATEMENT-SHA256SUMS)
  modules+=(SomewhereDenseSpec SomewhereDenseLocal SomewhereDenseProof)
fi
for module in "${modules[@]}"; do
  module_root="$source_dir"
  if [[ "$module" == BernerJuhaszSpec ]]; then
    module_root="$(cd "$source_dir/.." && pwd)"
  elif [[ "$module" == SomewhereDense* ]]; then
    module_root="$sibling_dir"
  fi
  lean -j 1 -DwarningAsError=true --root="$module_root" -o "$build/$module.olean" "$module_root/$module.lean" |
    tee "$build/$module.log"
  leanchecker "$module"
  printf '%s kernel replay passed\n' "$module"
done
python3 - "$build" <<'PYTHON'
from pathlib import Path
import re
import sys

expected = {
    "GameReductionProof": {"secondDefeat"},
    "FirstStrategyProof": {"firstDefeat", "conditionalGame"},
    "FrechetBridgeProof": {"frechetGame"},
    "TreeRefinementProof": {"treeRefinement"},
    "CutoffAmalgamationProof": {"cutoffAmalgamation"},
    "BoundingScaleProof": {"boundingScale"},
    "ScaleDiagonalProof": {"scaleRestriction", "scaleDiagonal"},
    "DowTreeProof": {"DowTree.dowTree", "bernerJuhasz"},
}
allowlist = {"propext", "Classical.choice", "Quot.sound"}
for module, names in expected.items():
    log = (Path(sys.argv[1]) / f"{module}.log").read_text()
    found = {}
    for line in log.splitlines():
        match = re.fullmatch(
            r"'TopologyChallenge\.BernerJuhasz\.(.+)' depends on axioms: \[(.*)\]", line
        )
        if match:
            name, axioms = match.groups()
            found[name] = set(axioms.split(", "))
    if found.keys() != names or any(axioms != allowlist for axioms in found.values()):
        raise SystemExit(f"Axiom audit failed for {module}: {found}")
print("Axiom allowlist passed")
PYTHON

if [[ -n "$sibling_dir" ]]; then
  grep -Fx "'TopologyChallenge.SomewhereDense.result' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/SomewhereDenseProof.log"
  printf 'Somewhere-dense axiom allowlist passed\n'
fi
