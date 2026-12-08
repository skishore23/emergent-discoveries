# Lean verification of the cone argument

The Lean sources use the authors’ finite graphs, complement homomorphisms, strong powers, spectral points and distance. [MetricSpec.lean](MetricSpec.lean) states the quantitative comparison, the classification modulo zero distance, and the isolated-case inequality. The full comparison and classification are checked with Tardif’s published fractional chromatic formula as an explicit hypothesis. The proof audit gives a second route to positivity using optimal fractional packings and covers. [Authors’ Lean revision](https://github.com/jzuiddam/asymptotic-spectrum-distance/tree/980ae7e38c828ab08cf04b701c60afa3f031b9bb) · [Proof audit](../AUDIT.md)

| Verified module | Scope |
| --- | --- |
| [ConeProof](ConeProof.lean) | Every cut preserves complement edges on its domain, the bonding map preserves edges, the base embedding reflects edges, and the product eligibility count is exact. |
| [FiniteCover](FiniteCover.lean) | A union bound counted over all lists guarantees a complete cover. |
| [PowerProof](PowerProof.lean) | A covering list yields an original strong-power cohomomorphism, with a disjoint target component for each tag. |
| [RateProof](RateProof.lean) | The explicit ceiling-plus-one number of copies suffices at every block length. |
| [PointProof](PointProof.lean) | Every spectral evaluation of a positive-height cone lies between the base evaluation and $(1+1/r)$ times it. The gap at the empty and nonempty complete classes is also checked pointwise. |
| [MetricProof](MetricProof.lean) | The distance is at most fractional clique cover divided by height, the cones converge, and a point at positive distance from either isolated class is at distance at least one. The module also proves the quantitative comparison and full classification conditional on the exact formula. |

## Reproduce

Use Lean `4.30.0` with the authors’ source at revision `980ae7e38c828ab08cf04b701c60afa3f031b9bb` and its manifest, which pins Mathlib to `c5ea00351c28e24afc9f0f84379aa41082b1188f`. In the pinned checkout, build the dependency first.

```sh
lake build +AsymptoticSpectrumDistance.Section2.Basic
```

Then run the build, axiom check and separate kernel replay from this directory.

```sh
bash replay.sh /absolute/path/to/asymptotic-spectrum-distance
```

The replay compiles these sources with warnings treated as errors and runs `leanchecker` in a separate process on every module. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The dependencies were built unchanged from the pinned upstream source. [Replay log](lean-replay.log)

The SHA-256 of the checked [metric statement](MetricSpec.lean) is `0f75e30c2730e5cb7f4a4a812c6264e4b25bebd0097e492d04659394db89902a`. The definitions match the manuscript’s layer count, apex edges, strong product and supremum distance. The proof of the converse classifies distance-zero copies together by spectral evaluation and separates them from every positive-distance class by at least one.

Formalizing the exact Tardif increment would discharge the hypothesis and give the strengthened publication target in one step. For the qualitative classification alone, a weaker positivity theorem would suffice by taking a distinct subsequence. A separate post-build scope and significance review is still required.
