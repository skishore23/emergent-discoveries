# Exact layer requirements for three-ledger stencils

A stencil has named cells and three ledgers. Each cell belongs to one row, one column and one material bin. At scale (q), the cell can appear in any number from zero through (q) of the binary layers. Every ledger quota is multiplied by (q) and counts across all layers. The input names and allowed cells remain fixed.

In the 16-cell example, each of the three pairs of ledgers has its own one-layer answer using the original cells. All three together force two alternating cycle coordinates to be (1/4) and (1/2). The first valid scale is four. The native decoder supplies the exact cell counts and one interval per cell so any requested layer can be recovered. The verifier checks the original row, column and material counts.

## Sparse compiler and exact obstruction

A row-column cycle with degree two and unit quotas alternates a variable (t) with its complement. A second cycle gives the complementary values. Named material bins select distinct cell occurrences to represent signed coefficients. A spare main/mirror cell pair forces the complement. This gives an affine bijection with any bounded signed integer equality system encoded in unary coefficients. At scale (q), exact lift requires that the corresponding coordinates be integer multiples of (1/q).

A chain whose equations double one coordinate to produce the next forces exactly (2^n) as the minimum scale with (8n) cells. Each material bin uses at most three cells. A separate binary-digit chain forces any prescribed positive divisor (D), with (O(1+log D)) cells and bin degree at most four. In both cases the valid scales are exactly the positive multiples of the divisor. Any two ledgers are an ordinary integral bipartite flow problem, so each pair still has a one-layer solution. [Proof](PROOF.md)

## Independent verification

The frozen packet has 20 source equation configurations, 18 exact checks of both real affine directions, 51 original scale-one pair witnesses, 85 exact joint scale decisions and 37 native layered reconstructions. It refuses two contradictory single equations and rejects 37 corrupted witnesses. Tests recover the cycle representation after relabeling the original stencil. An exact incidence-isomorphism audit found that four compiled sources repeat development stencils under new names. They are retained as regressions. The remaining 14 compiled configurations give 69 independently new scale decisions, 42 pair witnesses and 30 layered witnesses. The least scale 8,192 and the non-dyadic 1,021 case are among the new inputs. [Overlap audit](overlap-audit.json)

A 104-cell stencil requires exactly 8,192 layers and tests the adjacent infeasible scales. Its named interval witness also certifies (q=2^{95}), while (2^{95}+1) fails. A separately checked 112-cell stencil requires exactly 1,021 layers. Native elimination and equal-information integer solving agree within the checked scope.

Transportation universality, axial face embeddings and large axial denominators are established. The study gives a concrete sparse representation with explicit binary layer reconstruction and named pairwise witnesses. It carries no mathematical priority or comparative discovery advantage claim. [Transportation universality](https://doi.org/10.1137/040610623) · [Axial faces, Theorem 2.17](https://arxiv.org/abs/0907.1186) · [Axial denominator literature](https://www.sciencedirect.com/science/article/pii/S0377221707006674)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/three-ledger-stencil-refinement
python3.13 -B stencil_score.py --candidate-dir . --packet frozen-packet.json
```

The compiler uses the Python standard library. Original exact controls use Z3. [Freeze](freeze-review.json) · [Summary](heldout-summary.json) · [Full checks](verification.json)
