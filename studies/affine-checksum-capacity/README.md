# Exact first-winner capacity of affine checksum systems

Over the field with five elements, let a record `(x₁,x₂,x₃,x₄)` obey the two checks `x₁+x₃+x₄=1` and `x₂+x₃+2x₄=3`. A query may forbid one level per channel and accepts when the record avoids every stated exclusion. Assign each record to its first accepting query. The goal is the greatest number of distinct queries that get at least one record.

The constructor sees the checksum matrix and target. For each support of size two, three, or four, it constructs one original record with exactly that support. The query for a support forbids zero on precisely those coordinates. For example, the query for support `{1,2}` accepts `(1,3,0,0)`. Ordering larger supports before smaller ones makes every constructed record a first witness. The exact native verifier enumerated all 25 original records and all 1,296 distinct acceptance masks. The optimum is eleven. [Worked development search and native menus](data/native-probe.json)

## The theorem

Assume a prime field of order p, a rank-r checksum matrix on d coordinates with `1 ≤ r < d < p`, independent r-column subsets, and a target in no span of r−1 columns. The capacity is

```text
K(d,r) = sum of binomial(d,s) for s = r through d
```

The same quantity is the worst-case number of original candidates needed to preserve the exact first accepting index for every query over all fixed total cost orders. For joint queries on independent systems that accept by conjunction, the exact capacities multiply.

For the upper bound, encode acceptance by the product of the active coordinate differences and parameterize the affine solution set. Products of at most r factors lie in the space of polynomials of degree at most r in d−r variables. Count its monomials and add the remaining distinct-coordinate products. For the lower bound, the column and target guards allow every support of size at least r and provide the original witness construction. The two counts match. [Proof and construction cost](PROOF.md)

## Transfer and limits

The ordered certificate connects several earlier mechanisms. In the observation frontier, the signed difference has rank at most two and preserves the two relevant prefix choices under a fixed admissible suffix. In Latin squares, the product of three coordinate differences bounds the first-winning menu. In weighted graph and equation gluing, the analogous row basis preserves the exact native minimum. The shared rank and triangular-minor machinery is established. Its use here yields an exact prediction in the new affine domain.

The permutation repair optimum additionally needs the cut/join lower bound. One-round reconstruction additionally needs a feasible integral transportation flow on actual vertex–face incidences. These independent obligations identify the boundary of the acceptance-rank argument. [Detailed archive interpretations and counterexamples](ARCHIVE-INTERPRETATION.md)

## Independent checks

The frozen evaluation replayed 769 original witnesses on 13 new instances. Direct named search verified five optima, ordinary affine parametrization and elimination verified ten polynomial evaluation ranks, and three larger cases used the proved upper bound with independently replayed native menus. The largest compact input described more than 10¹⁸ original records and returned 466 witnessed winners. All 26 mutated outputs and six unsupported inputs were rejected. A development rank-check implementation used a stale row after elimination; the failed version and its replacement are retained. The original constructor was unchanged. [Independent summary](data/heldout-summary.json) · [Original checked certificates](data/verification.json) · [Development failure record](evaluation-v1-failure.txt)

## Reproduce

From the repository root, using Python 3.10 or later.

```sh
cd studies/affine-checksum-capacity
work=$(mktemp -d)
python3 -B checksum_cases.py "$work/affine-instances.json"
python3 -B checksum_score.py affine_checksum.py "$work/affine-instances.json" "$work/replay.json"
```

The related literature includes uniquely restricted matchings, Grundy covering, skew Hamming bounds, and zonotopal spaces of products of linear forms. The exact guarded affine capacity and original witness reconstruction are the inference tested here. Priority for that combination and superiority over the strongest informed ordinary workflow remain open. [Uniquely restricted matchings](https://cris.biu.ac.il/en/publications/uniquely-restricted-matchings-4/) · [Grundy covering](https://arxiv.org/abs/1601.07525) · [Skew Hamming bounds](https://arxiv.org/abs/2607.17261) · [Zonotopal algebra](https://arxiv.org/abs/0708.2632)
