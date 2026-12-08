# Scalar recovery on antipodal folded odd cubes

On the folded seven-cube there are 64 vertex words. Over the binary field, set every directional coefficient to zero. Each normalized equation forces its own vertex symbol to zero, so the solution space has dimension zero. With just one coefficient set to one, the equations equate the two symbols in each of 32 disjoint pairs. The all-ones rule gives a code of dimension 36. The same three cases determine the dimension for every choice of scalar coefficients.

## Checked statement

Fix $k\ge 2$, let $n=2^{2k}$, and work over any field of characteristic two. A native rule gives each of the $2k$ bit flips one coefficient shared across all vertices. The antipodal direction has its own shared coefficient. The diagonal coefficient is one. Put $c$ equal to one plus the sum of the directional coefficients.

| Condition | Kernel dimension |
| --- | --- |
| $c\ne 0$ | $0$ |
| $c=0$ and some bit-flip coefficient differs from the antipodal coefficient | $n/2$ |
| $c=0$ and all bit-flip coefficients equal the antipodal coefficient | $n/2+2^{k-1}$ |

In the last case the coefficients are all one. Barg and Zémor already give that nullity formula. Emergent's pinned result classifies every rule in the translation-invariant scalar class. Codex independently replayed the exact statement and reviewed its scope. The unrestricted storage problem and the rule class with coefficients varying on two cosets remain separate. This is a research checkpoint pending external priority and publication review. [Pinned statement](cycle-02/FoldedCubeStatementRev2.lean) · [Lean proof](cycle-07/Cycle07NativeSplit.lean) · [Post-build scope review](cycle-07/scalar-theorem-review.md) · [Barg and Zémor, Proposition 4](https://arxiv.org/pdf/2110.02378#page=10)

## Replay

Use Lean 4.36.0 and Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with its compiled dependencies available. Run from this directory.

```sh
bash cycle-07/replay-scalar.sh /path/to/lean-4.36.0/bin /path/to/mathlib
```

The script checks the pinned sources, builds with warnings as errors, enforces the allowed axioms and replays the two final modules through the separate kernel. It prints the elaborated proposition and the theorem that proves it. [Replay record](cycle-07/independent-lean-replay.log)
