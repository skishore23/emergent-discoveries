# Conjecture: Sharp size of a strict pentagon chart in one circle coordinate

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

Take native words whose first label belongs to {0,1,2,3} and whose
second label belongs to {0,1}. The chart sees one entire word. It
sends 0 when the first label is 0 or 1 and sends 1/2 otherwise.
The receiver only sees this circle coordinate. In the native
two-coordinate strong pentagon, a pair of these words is a nonedge
exactly when the first labels form 02, 03 or 13. Each such pair is
sent to antipodal points. The eight-word chart attains the maximum.

## Theorem

For every integer n ≥ 1, the largest induced domain in the length-n
strong pentagon power that admits a cohomomorphism to one circle
coordinate with separation strictly greater than 2/5 has size
2^(n+1). The output map is arbitrary and may identify words.
The ordinary fractional clique packing bound is (5/2)2^n.

Every source coordinate omits a label, since a full projection
would require five strict steps summing to an integer strictly
between 2 and 3. Split output representatives into five adjacent
bins. The source preimage of any neighboring pair is contained in a
native product window of side length two. Lift the window anchors
into the corresponding four-label paths. The parity of the total
anchor displacement excludes a five-step walk with one unit move
per step. The remaining intersection cases bound the union by two
full windows. Two disjoint native product cliques mapped to
opposite points attain the bound.

The theorem concerns one output coordinate. Its packing estimate
does not imply a separate factor loss for each output coordinate
in a joint chart. Rational noninteger left-continuity remains open.
[Original graph definitions and Problem 7.1](https://arxiv.org/html/2404.16763v2#S4.SS4)

## Verification

The original statement and its definitions were pinned before proof
development. The exact Lean statement is in
[OneCoordinateSpec.lean](formal/OneCoordinateSpec.lean) and the
claim from the rebuilt proof is in [CLAIM.txt](formal/CLAIM.txt).
The clean build used Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The separate kernel
replay checked all seven modules. The theorem uses the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

```bash
./formal/replay_lean.sh /path/to/mathlib /path/to/lean-4.36.0/bin
```

[Scope review](formal/SCOPE.md) ·
[Clean replay log](formal/FULL-REPLAY.log) ·
[Post-build review](formal/POST-BUILD-REVIEW.md)
