# Which affine predicates admit single-exponential support rank?

A rule for binary affine systems can reject intersections of dimension 0, 6, 12 and so on, and accept all other nonempty intersections. Over the field with three elements, the best dimension-invariant representation has rank growing as 16 to the ambient width, up to constant factors. Over the field with nine elements, the base is eight. Changing the coefficient field preserves every original query answer. [Independent field calculation](extension-development-results.json)

## The theorem

Fix an odd finite coefficient field of characteristic p. Let m be the multiplicative order of 2 in its prime subfield. A dimension-invariant matrix entry may take any nonzero field value when a given dimension is accepted, and that value may vary with the ambient width. Empty intersections have zero entry.

A nonzero Boolean dimension predicate admits single-exponential rank in this class exactly when it is periodic from dimension zero and its period divides m times a power of p. In the periodic case, let J be the least degree of an affine inclusion expansion whose nonzero values realize the predicate. The optimal rank is

```text
Theta(2^((J+1)n))
```

for ambient dimension n. Every other predicate has rank growing faster than any fixed exponential. The zero predicate has rank zero. The restriction to dimension-invariant entries is essential to the stated theorem. [Proof](proof-01.md)

The affine inclusion columns have periods determined by the Gaussian and ordinary Lucas identities. Their coefficient matrix is triangular, so a full allowed period can encode any amplitudes on that period. The lower proof uses a fixed initial range of dimensions in which every successful encoding must choose a sufficiently large degree. This covers the possibility that an encoding for a particular width also uses coefficients near the top, where some individual rank terms are small.

In the worked period-six example, degree three is necessary over the prime field. With an extension element α outside the prime field, a degree-two expression distinguishes the same accepted dimensions. The underlying binary equations and original solution coordinates are unchanged. [Modular subspace intersections](https://www.sciencedirect.com/science/article/pii/S0195669885800093) · [Gaussian coefficient congruences](https://link.springer.com/article/10.1007/s00026-019-00461-8)

## Verification

The frozen replay gives 17 exact classification and finite-rank checks, 391 original query decisions, and 218 explicit affine solution witnesses. The dimension-filtered cached native comparator and compiled representation each visit 1,633 records on this replay. The verifier rejected 43 answer mutations and eight input guards. Before the freeze, independent review corrected a missing affine translation factor in the exponent. The published bound, solver and replay use the corrected value. [Verification summary](heldout-summary.json) · [Pre-freeze correction](development-exponent-audit-01.txt)

This extends the fixed-threshold affine result to a classification of all dimension predicates in the specified invariant model. It gives no general minimum rank outside that model or empirical speed or research-procedure advantage. [Fixed-threshold affine result](../affine-continuation-minimum-rank/README.md)

## Reproduce

Use Python 3.13 on Unix. The independent runner imports the original assignment oracle from the previous affine study.

```sh
scratch=$(mktemp -d)
reference=../affine-continuation-minimum-rank
PYTHONPATH="$reference" python3 -B kernel_cases.py "$scratch/packet.json"
PYTHONPATH="$reference" python3 -B kernel_score.py affine_period.py "$scratch/packet.json" "$scratch/verification.json"
```

The solver reads one JSON request from standard input. Use the included frozen packet for independent replay without regeneration. [Solver schema](schema.md)
