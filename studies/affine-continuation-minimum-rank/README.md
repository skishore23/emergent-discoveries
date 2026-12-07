# Minimum support rank for affine equation continuations

Two named records, first and second, both say that binary variable x is zero. Variable y remains free. The request accepts consistent systems with odd-dimensional solution spaces. If first is withdrawn, second wins and returns the point (0,0) and the kernel direction (0,1). The two records belong to different representative layers because they have distinct original identities. Restricting y to zero leaves a point and changes the acceptance decision. [Input and output example](schema.md)

## The theorem

Let p be an odd prime and m the multiplicative order of 2 modulo p. Fix a threshold 1 ≤ k < m. A candidate and an affine continuation are compatible when their combined binary equations are consistent and the dimension of their affine intersection has residue at least k modulo m.

Let R be the number of affine k-dimensional subspaces of the ambient binary space. Count the k-dimensional affine subspaces contained in the intersection, modulo p. The count is nonzero exactly for compatible pairs. It is the inner product of the two original containment vectors. On the k-dimensional subspaces themselves the compatibility matrix is an identity. As a result R is the minimum possible exact support rank across all coefficient fields. For fixed m and k, R is single exponential in ambient dimension. The forced Boolean matrix over the binary coefficient field has rank exponential in the square of that dimension. [Proof](proof-01.md) · [Earlier binary rank theorem](../continuation-rank/README.md)

For an ordered catalogue and a budget of b withdrawn original IDs, the sharp universal representative size is (b+1)R. Keep b+1 disjoint ordered layers of independent original records. If a record is omitted, it has a dependence on earlier original records in every layer. Up to b withdrawals leave one dependence intact. New equations common to all records can be intersected with the continuation, or viewed as a projection of the containment coordinates, preserving each dependence. The returned point and kernel basis solve the original combined equations. Taking b+1 named copies of every k-dimensional affine subspace forces equality in the size bound.

## Independent replay and ordinary controls

The frozen replay verifies 289 original queries and 163 reconstructed affine solution sets across ten catalogue configurations. Two forcing groups require all 86 distinct original names. An independent modular audit of the dimension-residue predicate with period three and threshold one gives binary rank 42 and minimum support rank 28 at width three. The common restriction, full layer certificates and malformed inputs are independently checked. The two forcing configurations share a descriptive label and remain distinguishable by their recorded parameters and original requests. [Replay summary](heldout-summary.json)

The cached native solver retained 141 rows, the same as the representative implementation on these cases. It had lower observed compilation time. The theorem separates coefficient representations and proves an exact worst-case native storage bound. It establishes no advantage over unrestricted native computation. The modular count and resilient span arguments use established algebraic tools. [Modular subspace intersections](https://www.sciencedirect.com/science/article/pii/S0195669885800093) · [Gaussian congruences](https://link.springer.com/article/10.1007/s00026-019-00461-8) · [Fault-tolerant matroid bases](https://arxiv.org/abs/2506.22010)

## Reproduce

Run from this directory with Python 3.13. The solver and independent replay use the standard library.

```sh
scratch=$(mktemp -d)
python3 -B affine_cases.py "$scratch/packet.json"
python3 -B affine_score.py affine_continuation.py "$scratch/packet.json" "$scratch/verification.json"
```

You can use the included `frozen-packet.json` directly. [Solver schema](schema.md)
