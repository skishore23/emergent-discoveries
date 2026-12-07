# Exact capacity for ranked spanning-tree failure policies

A three-site network has a bridge A and three parallel links B, C and D on its other leg. It also has a loop L. The operator ranks the backup trees {A,B}, {A,C} and {A,D} in that order. With no failure the first tree wins. With B removed the second wins, and with B and C removed the third wins. A two-link failure budget therefore exposes three different winners. These are all the original spanning trees. A general bound based only on tree size and failure budget gives six. Accounting for the graph gives exactly three.

## The theorem

Let G be a connected undirected multigraph with n vertices and m named edges. Put r = m − n + 1. Let f_j count sets of j edges whose removal leaves G connected, and set

```text
h(z) = sum from j=0 to r of f_j z^j (1 − z)^(r − j).
```

Under failures of at most k edges, the maximum number of spanning trees that can each be first to survive in a ranked list is exactly the sum of h_i for i from zero through min(k,r). For any fixed candidate list with arbitrary tree weights and a fixed tie order, an original sublist of at most that size preserves the exact first accepting identity for every allowed failure. The worst case attains the same bound. A query that breaks connectivity has no winner. Bridge, loop and parallel edge labels survive the construction.

Tree complements are the bases of the cographic matroid. A generic affine section of its coordinate arrangement has a point supported on each original tree complement. The squarefree monomial for a failed edge set is nonzero at that point precisely when the failure misses the tree. The degree filtration bounds the rank of all queries of size at most k by the partial h-vector sum. Retaining independent original rows in weight order preserves the first winner on every query. Lexicographic basis shelling provides matching original witnesses, one tree and its first successful failure for each position in a tight list. [Proof and costs](proof.md)

## How this connects to earlier results

The shared theorem uses a finite-dimensional space of query evaluations with the original accept/reject pattern preserved by nonzero entries. It bounds the length of a triangular sequence of witnesses and preserves original minimum-cost answers through linear elimination. A two-dimensional space explains the two-offset rule for distinguishing paired trees. A space of dimension eight gives the upper bound for Latin-square menus. For glued graphs and binary equations, active zeta coordinates give the different continuation ranks. In the network example the filtration makes a new, sharp prediction. The abelian Latin refinement, the optimal sequence of permutation swaps and the integral lift of transportation each require additional proofs. [Archive connections](proof.md#3-archive-transport-and-limits)

## Independent checks

The fixed replay contains 23 cases across nine graph designs, including empty graphs on one vertex, bridges, parallel edges, loops and repeated tree candidates with exact rational ties. The independent checker verified 180 original tree/failure certificates and 531 exact weighted winner queries. Direct native exhaustive optimization agreed in all 19 tractable cases. Independent modular evaluation agreed on the dimension in all 23. Eight cases sharpened the generic binomial bound. The verifier also rejected 23 removed-witness mutations and five malformed inputs, including an out-of-range tree label repaired before the freeze. [Replay summary](heldout-summary.json) · [Development guard record](guard-audit-v1.txt)

For edge-additive weights, recomputing a minimum spanning tree after deletion is an ordinary exact control. For arbitrary fixed tree weights, scanning the complete ranked input returns the exact winner identities. Ordinary cographic face counting and lexicographic restriction sets already recover the numerical bound and the lower construction. The theorem proves what survives arbitrary rankings. The included implementation enumerates candidates and failures and establishes no runtime or discovery-procedure advantage.

## Reproduce

With Python 3.10 or later, run from this directory. The temporary directory arguments must refer to unused paths.

```sh
scratch=$(mktemp -d)
python3 -B graph_cases.py "$scratch/packet.json"
python3 -B graph_score.py cographic.py "$scratch/packet.json" "$scratch/verification.json" "$scratch/instances"
```

You can use `frozen-packet.json` instead of regenerating the packet. The checker uses standard library exact rational arithmetic for weight order and an independent modular rank computation for the oracle.

The argument uses established representative-family, shelling and face-ring tools. Priority for the stated application has not been established. [Weighted representative families](https://arxiv.org/abs/1304.4626) · [Matroid h-vectors](https://arxiv.org/abs/1201.2915) · [Stanley–Reisner rings](https://www.cambridge.org/core/books/abs/cohenmacaulay-rings/stanleyreisner-rings/76CAAB8AC0ED9117F80C85731D11B8F7)
