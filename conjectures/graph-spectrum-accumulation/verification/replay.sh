#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "Usage: bash replay.sh /path/to/pinned/asymptotic-spectrum-distance" >&2
  exit 2
fi

sources=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd -- "$1"
revision=980ae7e38c828ab08cf04b701c60afa3f031b9bb
mathlib=c5ea00351c28e24afc9f0f84379aa41082b1188f
[[ $(git rev-parse HEAD) == "$revision" ]]
[[ $(lake env lean --short-version) == 4.30.0 ]]
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$mathlib" ]]

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}

echo "Upstream $revision"
echo "Mathlib $mathlib"
lake env lean --version

for module in ConeSpec ConeProof FiniteCover PowerSpec PowerProof RateSpec RateProof \
    PointSpec PointProof MetricSpec MetricProof ConeSeparation Accumulation \
    DensitySpec ShiftRank CanonicalExtension ShiftFiniteBound DensityCounterexample; do
  echo "Building $module"
  lake env lean -DwarningAsError=true --root="$sources" \
    -o "$scratch/$module.olean" "$sources/$module.lean" | tee "$scratch/$module.log"
  if sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' "$scratch/$module.log" |
    tr ',' '\n' | sed 's/^ *//;s/ *$//' | grep -Env '^(propext|Classical\.choice|Quot\.sound)$'; then
    echo "Unexpected axiom in $module" >&2
    exit 1
  fi
  lake env leanchecker "$module"
  echo "Separate kernel replay passed for $module"
done
