# Conjecture: Sparse inverse bins force exponential loss at the pentagon

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

Suppose an inverse rule reconstructs one source digit as \(y_1+y_2\)
modulo five from two output bins. In the product window
\(\{0,1\}\times\{0,1\}\), the bin assignments \((0,0)\) and \((1,1)\)
would reconstruct source labels 0 and 2. Those source labels
distinguish. The positions in the common output window cannot witness
strict circle separation, so the two assignments cannot both occur
inside such a window. The proof counts the loss from many disjoint
rules that fail this way.

## Checked statement

Let \(D\) be an arbitrary subset of \((\mathbb Z/5)^n\). A native
pair distinguishes when some source difference is \(\pm2\) modulo
five. The chart assigns each input \(m\) circle positions. It preserves
every native distinction at circular distance strictly above \(2/5\)
in some output. Each position has a half-open bin of width \(1/5\),
and its offset can depend on the entire input.

Suppose for each source digit a fixed set of at most \(K\) output
bins determines it on \(D\), where \(K\ge1\). The bin map and the
decoding functions may be nonlinear. One output bin may appear
in arbitrarily many decoding rules. Put \(L=10^6(K+1)^2 10^K\).
The checked implication is
\[
  Lm\le(L+1)n\quad\Longrightarrow\quad |D|^L 2^n\le 5^{Ln}.
\]
Thus the retained density is at most \(2^{-n/L}\).
[Literal specification](formal/SparseInverseSpec.lean) ·
[Generated claim](formal/CLAIM.txt)

Fixing the heavily used bins keeps a slice with at least the
same normalized bin density. A disjoint collection of violating
local rules loses a multiplicative factor in averaged output window
occupancy. The remaining scalar rules on the full reflexive strong
pentagon product are signed coordinate projections or have at most
three values. High source density therefore forces many distinct
matched coordinates. Strict window dilation on those coordinates
then gives a conflicting density bound. [Proof assembly](formal/SparseInverseProof.lean)

The earlier affine result allows dense linear dependencies between
bins and source labels. This result allows nonlinear local decoding
with arbitrary shared supports. The unrestricted chart problem in
Problem 7.1 remains open. [Affine draft](https://github.com/skishore23/emergent-discoveries/pull/29) ·
[Original Problem 7.1](https://arxiv.org/html/2404.16763v2#S7)

## Reproduction

The statement was independently reviewed and pinned before proving
it. A clean Lean 4.36.0 build used Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with warnings as errors.
The check separately replayed 13 sparse-inverse modules and the
eight affine geometry and counting dependencies with `leanchecker`.
The theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`. The script regenerates the formal claim.

From this study's directory, with the Mathlib dependency cache built:

```sh
./formal/replay_lean.sh /path/to/mathlib /path/to/lean/bin ../arbitrary-domain-affine-bins/formal
```

[Clean build and replay](formal/FULL-REPLAY.log) ·
[Scope review](formal/SCOPE-REVIEW.md) ·
[Independent post-build review](formal/POST-BUILD-REVIEW.md)
