# Lean verification of the graph results

The Lean sources use the authors’ finite and infinite graphs, complement homomorphisms, strong powers, spectral points and distances. `finiteGraphAccumulation` proves the exact qualitative classification in [MetricSpec.lean](MetricSpec.lean) without Tardif’s formula. The stronger quantitative comparison is checked under that formula as an explicit hypothesis. `finiteGraphsNotDense` proves the fixed countable counterexample in [DensitySpec.lean](DensitySpec.lean). [Authors’ Lean revision](https://github.com/jzuiddam/asymptotic-spectrum-distance/tree/980ae7e38c828ab08cf04b701c60afa3f031b9bb) · [Proof audit](../AUDIT.md)

| Verified module | Scope |
| --- | --- |
| [ConeProof](ConeProof.lean) | Every cut preserves complement edges on its domain, the bonding map preserves edges, the base embedding reflects edges, and the product eligibility count is exact. |
| [FiniteCover](FiniteCover.lean) | A union bound counted over all lists guarantees a complete cover. |
| [PowerProof](PowerProof.lean) | A covering list yields an original strong-power cohomomorphism, with a disjoint target component for each tag. |
| [RateProof](RateProof.lean) | The explicit ceiling-plus-one number of copies suffices at every block length. |
| [PointProof](PointProof.lean) | Every spectral evaluation of a positive-height cone lies between the base evaluation and $(1+1/r)$ times it. The gap at the empty and nonempty complete classes is also checked pointwise. |
| [MetricProof](MetricProof.lean) | The distance is at most fractional clique cover divided by height, the cones converge, and a point at positive distance from either isolated class is at distance at least one. The module retains the conditional quantitative comparison. |
| [ConeSeparation](ConeSeparation.lean) and [Accumulation](Accumulation.lean) | Tight packing support reaches the top layer, ruling out an apex cover at the base cost. Strictly decreasing positive distances yield the exact qualitative classification. |
| [ShiftRank](ShiftRank.lean) | Every strong power has clique-cover number at least the power of the first-label alphabet size. An infinite spectral evaluation attains at least that alphabet size. |
| [CanonicalExtension](CanonicalExtension.lean) and [ShiftFiniteBound](ShiftFiniteBound.lean) | Finite induced suprema give a spectral extension, and every finite induced part of the witness graph has fractional clique cover at most four. |
| [DensityCounterexample](DensityCounterexample.lean) | The specified graph is countable and its distance from every finite graph is at least one half. |
| [PentagonAlignment](PentagonAlignment.lean) and [PentagonCircle](PentagonCircle.lean) | The maximum induced domain for a bin-preserving map of the $n$-fold pentagon to the $n$-fold closed circle is $4^n$. The real distance calculation proves equivalence between the finite order predicate and native graph cohomomorphisms. A product deletion attains the maximum. |

## Reproduce

Use Lean `4.30.0` with the authors’ source at revision `980ae7e38c828ab08cf04b701c60afa3f031b9bb` and its manifest, which pins Mathlib to `c5ea00351c28e24afc9f0f84379aa41082b1188f`. In the pinned checkout, build the dependency first.

```sh
lake build +AsymptoticSpectrumDistance.Section2.Basic \
  +AsymptoticSpectrumDistance.Prerequisites.AsymptoticSpectrumInfiniteGraphs.AsympSpecDistanceInf \
  +AsymptoticSpectrumDistance.Section4.CircleGraphs
```

Then run the build, axiom check and separate kernel replay from this directory.

```sh
bash replay.sh /absolute/path/to/asymptotic-spectrum-distance
```

The replay compiles these sources with warnings treated as errors and runs `leanchecker` in a separate process on every module. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The dependencies were built unchanged from the pinned upstream source. [Replay log](lean-replay.log)

The SHA-256 of the checked [accumulation statement](MetricSpec.lean) is `0f75e30c2730e5cb7f4a4a812c6264e4b25bebd0097e492d04659394db89902a`. The SHA-256 of the checked [density statement](DensitySpec.lean) is `d27ebda2c4b49ad48bdf7a8c6cd6155ae4db5d06ec4f14ecf754689f115cdb28`. The replay prints the elaborated definitions and theorem names verbatim.

The SHA-256 of the checked [pentagon circle statement](PentagonCircleSpec.lean) is `c4df092984d2052463a01e921faa012bfa1ab75ed0a7b6cc42b48bd2a2f75ecb`. The [order predicate statement](PentagonAlignmentSpec.lean) is `e39038f60da12ec5ff62e11c7c798d96e3f4aa830717ebe863f31c812f0c79fc`. General rational boundaries, unequal block lengths and arbitrary coordinatewise bin functions are proved in the manuscript and remain outside the Lean theorem. [Manuscript](../LEFT-CONTINUITY.md)

The unconditional results support the qualitative original questions. Formalizing the exact Tardif increment would give the strengthened quantitative cone statement. Public theorem release remains subject to separate scope and significance review.
