# Which continuation predicates admit small linear summaries?

Suppose two graph fragments share terminals 0 and 1. The first available fragment costs zero and joins the terminals through a private vertex. The second costs one and leaves them apart. The supplied continuation attaches a private vertex to terminal 1. We want exactly two connected components after gluing. The solver sees both weighted fragments and the predicate. It can discard the cheaper fragment because its terminals are already connected. The checker glues the actual input fragments, keeps their private vertices disjoint, and finds that only the cost-one fragment works. [Worked example](data/worked-graph.json)

## The classification

For each boundary size n, form the binary matrix whose rows and columns are original boundary states. An entry is one when the result of gluing satisfies a fixed Boolean predicate. Graph fragments are glued on named terminals, with every component meeting a terminal. Homogeneous binary equations are combined on named variables. Their observations are the number of connected components and kernel dimension, respectively.

| Original problem | Exactly when full indicator rank over F₂ is at most Cⁿ for some fixed C |
| --- | --- |
| Graph component count | The predicate is eventually periodic with a power-of-two period, allowing period one |
| Binary kernel dimension | The predicate is eventually constant |

Outside the specified class in either domain, the nth root of the rank tends to infinity. For eventually periodic predicates on the obstructed side the graph rank is 2^Θ(n log n) and the binary rank is 2^Θ(n²). These bounds concern linear factorizations of the full Boolean indicator over F₂. [Proof with exact rank formulas](PROOF.md)

The same odd-count predicate illustrates the distinction. Gluing graphs on four terminals gives rank 14 of 15, and the asymptotic exponential base is three. Combining equations on four variables gives rank 66 of 67, and the asymptotic rank is 2^Θ(n²). Join incidence yields the factorization in both domains. For partitions, the surviving coordinates depend on falling factorials applied to the sequence shift. For binary subspaces, all Gaussian counting coefficients are odd and the transform becomes a first difference. This creates different thresholds from the same modeling pattern.

## Computing original witnesses

The algorithm directly enumerates the nonzero incidence features and scans original fragments in order of exact weight, retaining the independent feature rows. If a discarded fragment accepts a continuation, a weighted row-basis argument finds an earlier retained fragment that also accepts it. The returned index refers to an actual input graph or system. Exact minimum weight, tie order, and infeasibility are checked in the original semantics. [Solver](continuation.py) · [Separate native verifier](verify.py)

The independent frozen replay checked 50 original workload families, 5,035 continuation queries including 834 infeasible ones, and 750 verified solver/control trials. It rejected 49 altered answers and seven unsupported inputs. The controls included native search, exact state deduplication, full indicator rows, and ordinary generic lattice inversion. The generic lattice inversion and the coefficient method retained exactly the same original basis in all 50 cases. Closed-form enumeration saves work over generic inversion on these workloads, and ordinary deduplication was faster in the binary aggregate. An equally informed ordinary method can use the same formulas and basis. The proof supplies a rank obstruction and constructive witness summaries. A runtime advantage against the strongest informed control and a causal discovery advantage remain open. [Frozen summary](data/heldout-summary.json) · [Raw replay](data/verification.jsonl.gz)

## Reproduce

From the repository root, using Python 3.10 or later.

```sh
cd studies/continuation-rank
work=$(mktemp -d)
python3 -B continuation.py < data/worked-graph.json > "$work/witness.json"
python3 -B verify.py data/worked-graph.json "$work/witness.json"
python3 -B rank_cases.py "$work/frozen-cases.json"
python3 -B rank_eval.py score . "$work/frozen-cases.json" "$work/replay.jsonl"
```

The join matrix and weighted representative basis are established techniques. The result here is the exact predicate classification, rank formulas, and verified transfer between the graph and equation semantics. Priority for the classification remains open. [Join matrices](https://arxiv.org/abs/1110.4953) · [Rank-based representatives](https://arxiv.org/abs/1211.1505) · [Practical rank-based evaluation](https://arxiv.org/abs/1305.7448)
