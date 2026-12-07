# Affine support rank without invariant entries

Consider two binary equation systems acceptable exactly when they have one joint solution. With four variables, the Boolean matrix of all original affine systems has rank 307 over the field with three elements. Let every accepting pair choose either nonzero coefficient independently. Squaring all entries recovers the same Boolean matrix. A rank-r matrix has a square of rank at most r(r+1)/2, so every such representation has rank at least 25. The direct identity on original point systems gives a smaller lower bound of 16. The exact unrestricted rank for this example remains open in the study. [Worked check](development-results.json)

## What symmetry can and cannot change

Fix an odd finite coefficient field with characteristic p and order p to the power e. A Boolean rule selects allowed dimensions of nonempty binary affine intersections. All accepting pairs may choose arbitrary nonzero coefficients, with no dependence on dimension required. The least possible rank grows at most single exponentially exactly when the rule is periodic from dimension zero, with a period dividing the order of two modulo p times a power of p. In all other cases the nth root of the minimum rank tends to infinity. [Proof](proof.md)

The preceding invariant theorem supplies the upper encodings for the periodic cases. For the lower bound, raising any support matrix to the entrywise exponent p^e−1 produces its literal Boolean indicator. The Frobenius factors of that power give the explicit bound

```text
rank(indicator) <= binom(rank(support) + p - 2, p - 1)^e.
```

Since the field is fixed, this is a fixed polynomial in the support rank. The Boolean indicator inherits the earlier superexponential lower bound for excluded periods. This proves the same growth boundary without imposing symmetry. The proof does not give the optimal unrestricted exponential base inside the admitted regime. [Invariant period theorem](../dimension-invariant-affine-kernels/README.md) · [Hadamard powers](https://web.stanford.edu/class/cs114/readings/JL-Alon.pdf)

## Independent verification

The replay verifies 19 configurations, including 16 complete original matrices and 576,048 native indicator pairs. It checks eight supplied support matrices, 240 original queries and 92 native affine solution witnesses. Ten configurations have matching unrestricted lower and upper certificates. Three power bounds improve on the exhibited identity lower bounds. The independent checker rejects 41 corrupted results and seven invalid inputs. [Verification summary](heldout-summary.json)

## Reproduce

Use Python 3.13, from this study directory. The independent controls import native affine and invariant-rank oracles from the earlier studies.

```sh
scratch=$(mktemp -d)
references=../affine-continuation-minimum-rank:../dimension-invariant-affine-kernels
PYTHONPATH="$references" python3 -B unrestricted_cases.py "$scratch/packet.json"
PYTHONPATH="$references" python3 -B unrestricted_score.py affine_rank.py "$scratch/packet.json" "$scratch/verification.json"
```

The solver reads one JSON object from standard input and uses the standard library. The result distinguishes certified bounds from exact unrestricted ranks. [Schema](schema.md)
