#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
  echo "Usage: bash replay-scalar.sh /path/to/lean-4.36.0/bin /path/to/mathlib" >&2
  exit 2
fi

sources=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
lean_bin=$(cd -- "$1" && pwd)
mathlib=$(cd -- "$2" && pwd)
export PATH="$lean_bin:$PATH" LEAN_NUM_THREADS=1
[[ $(lean --short-version) == 4.36.0 ]]
[[ $(git -C "$mathlib" rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cp "$sources/../cycle-02/"{FoldedCubeStatementRev2.lean,TwoCosetStatement.lean} "$scratch/"
cp "$sources/../cycle-04/"{Cycle04Proof.lean,Cycle04ScalarSquare.lean} "$scratch/"
cp "$sources/../cycle-05/Cycle05Commutator.lean" "$scratch/"
cp "$sources/"{Cycle07FourChannel.lean,Cycle07NativeSplit.lean} "$scratch/"
cd "$scratch"
shasum -a 256 -c <<'HASHES'
17521a4c0d42b1089be266ea4956a05c7e9afda507b7fef55381c20806e4ae89  FoldedCubeStatementRev2.lean
8ecc6664cb980f5405a6ce7843f72ad94276fb16f2d7d3709ea096638fed750e  TwoCosetStatement.lean
68cad7cb7f2e309cdaed606a0cea4502c0376405b942770403792847fb762276  Cycle07FourChannel.lean
0ba0cd4bc1ec78f7f5f8d99e7c04aa797cddbd50de36e699d61ce986c407d9a7  Cycle07NativeSplit.lean
HASHES

export LEAN_PATH="$scratch"
cd "$mathlib"
lean --version
for module in FoldedCubeStatementRev2 TwoCosetStatement Cycle04Proof Cycle04ScalarSquare \
              Cycle05Commutator Cycle07FourChannel Cycle07NativeSplit; do
  printf 'Building %s\n' "$module"
  lake env lean -DwarningAsError=true --root="$scratch" \
    -o "$scratch/$module.olean" "$scratch/$module.lean" | tee "$scratch/$module.log"
done

python3 - "$scratch/"{Cycle07FourChannel,Cycle07NativeSplit}.log <<'PY'
from pathlib import Path
import re
import sys

source = "\n".join(Path(name).read_text() for name in sys.argv[1:])
dependencies = re.findall(r"depends on axioms: \[([^\]]*)\]", source)
assert len(dependencies) == 5 and "scalarDimension_proved" in source
allowed = {"propext", "Classical.choice", "Quot.sound"}
for row in dependencies:
    assert set(part.strip() for part in row.split(",")) <= allowed
PY

for module in Cycle07FourChannel Cycle07NativeSplit; do
  lake env leanchecker "$module"
  printf 'Separate kernel replay passed for %s\n' "$module"
done

cat > "$scratch/Claim.lean" <<'CLAIM'
import Cycle07NativeSplit

#print Emergent.FoldedCube.Rev2.ScalarDimension
#check Emergent.FoldedCube.Rev2.scalarDimension_proved
CLAIM
lake env lean -DwarningAsError=true --root="$scratch" "$scratch/Claim.lean"
