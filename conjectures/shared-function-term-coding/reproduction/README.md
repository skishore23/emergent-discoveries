# Reproduce the shared-function relay calculations

From this directory, use a C++20 compiler and Python 3.11 or newer.
Run Python without disabling assertions.

```sh
set -eu
work=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror relay_exact.cpp -o "$work/exact"
c++ -std=c++20 -O3 -Wall -Wextra -Werror relay_replay.cpp -o "$work/replay"
"$work/exact" > "$work/exact.txt"
"$work/replay" > "$work/replay.txt"
diff -u evidence/relay-primary.txt "$work/exact.txt"
diff -u evidence/relay-independent.txt "$work/replay.txt"
python3 -B verify_relay.py "$work/exact.txt" "$work/replay.txt" > "$work/relay.json"
python3 -B verify_fiber_tails.py > "$work/tails.json"
diff -u evidence/relay-verification.json "$work/relay.json"
diff -u evidence/fiber-tails.json "$work/tails.json"
```

The native output is alphabet size, maximum, number of tables scored, and
the entries of one maximizing table in row-major order. The two covers
use different canonicalization rules and different ways of scoring tables.
The Python replays preserve ordered input tuples, including repeated values.
[Search invariants](../MANUSCRIPT.md#3-exact-small-alphabet-replay)

The Lean files compile with Lean 4.30.0 and Mathlib
c5ea00351c28e24afc9f0f84379aa41082b1188f. The replay script takes the
path to a Lake project whose dependencies are built at these revisions.
Run it as `bash replay_lean.sh /path/to/lake/project`. It checks the
original four-term statement, runs a separate kernel replay and enforces
the axiom allowlist. [Statement](RelaySpec.lean) · [Proof](RelayProof.lean) ·
[Recorded replay](evidence/lean-replay.txt)
