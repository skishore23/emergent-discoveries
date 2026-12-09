# Original-semantics scope review

Accepted and pinned before theorem proof development. The specification
SHA-256 is `159c1a6030a1236bfa2f530d6ee2a3b650abaf979990ff594970a7f47c65b544`.
It elaborates on Lean 4.36.0 with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The native five labels and original inputs are all words in Fin n → Fin 5.
A pair distinguishes exactly when one cyclic difference is ±2, in accord
with the authors' strict-distance fraction graph at 5/2. The separate
scope replay checks the modular subtraction relation for every native
label pair. The output is an arbitrary map on the finite induced domain
into real representatives in [0,1), which covers every circle map and
allows all target collisions. For a pair with representative absolute
difference d, the circular distance min(d,1-d) is strictly above 2/5
precisely when 2/5<d<3/5. The same scope replay checks the scalar
inequality. Thus the Lean predicate preserves the original strict
semantics. The upper claim is universal for n≥1 and the lower claim
constructs an attaining domain and map for each such n. The statement
does not assert tensorization to multiple output coordinates.

[Original authors' definition](https://arxiv.org/html/2404.16763v2#S4)
