# Geometry of Observability · cheapest distinguishing queries on trees

Take two unit-edge trees on leaves 0 through 4. Their rooted shapes are `[[[0,1],[2,3]],4]` and `[[[0,2],[1,3]],4]`. A query selects leaves, and the answer is the minimum number of edges to cut to separate the selected leaves from the rest. The cost of a query is the number of selected leaves. After processing leaves 0, 3, 1, and 2, the selections `{0,1}` and `{0,3}` leave the same state at both active roots. With leaf 4 unselected, `{0,1}` gives cut values 1 and 2, while `{0,3}` gives 2 and 2. Keeping just the cheapest prefix at each live state falsely reports equality under this schedule and tie rule. Keeping two prefixes with distinct accumulated differences recovers the exact minimum-cost witness `{0,1}`. Whole-tree cut computation checks the original answers and rules out smaller witnesses. [Development fixtures](development-fixtures.json) · [Archived answers](expected.json)

## Two records suffice for the search objective

Process both trees in one fixed leaf order. A subtree reduces as soon as its leaves have arrived, and its parent can then use its summary. For each subtree let $C(0)$ and $C(1)$ be its internal costs conditional on the root label, with $c=\min(C(0),C(1))$. Across a unit attachment to a parent with label $p$, its contribution is $\min_s(C(s)+[s\ne p])$. This is $c$ plus one exactly when the parent's label is excluded from the optimal root-state set. A binary reduction adds one to the children's combined minima when their strict preferences oppose. The new preference is the sign of the sum of the child preferences in $\{-1,0,1\}$. At a free root the accumulated minimum is the cut value.

An exact search row consists of the live preferences on both sides, the signed difference $d$ of accumulated minima, and an original prefix witness with its cost and tie rank. At a fixed seam, a fixed continuation acts identically on all rows with a common live signature. It adds one common value $\delta$ to their differences. The continuation gives equal cut values precisely when $d=-\delta$. Keep the cheapest prefix for each distinct difference and then retain the two cheapest of those records. For a particular continuation, the cheapest eligible record is among the retained two because the continuation forbids at most one difference.

The invariant holds after each event. An event with fixed input choice translates the difference and the prefix rank uniformly for records with the same live signature. The query-cost increment is shared and the new input bit is fresh. When rows from different predecessors merge, the cheapest eligible record in the union is the cheapest eligible record from one of its constituent sets. Thus translation, merging, and truncation preserve the invariant. At the end choose the cheapest record with nonzero difference or certify equality if none remains. Reevaluate the returned labeled subset in each original tree to recover its two numeric answers. [Full search](frontier.py) · [Two-record search](refined.py) · [Native verifier](independent_native.py)

## A growing number of pointwise classes at fixed width

Join $2k$ quartet blocks in a left-deep tree on each side, with disjoint labels in consecutive blocks. Within a block use resolutions `01|23` and `02|13`, respectively. The three local subsets `{0,1}`, `{0,3}`, and `{0,2}` leave both block roots neutral and give differences $-1,0,1$. Joining neutral roots adds zero new difference. Process labels block by block. At the seam after the first $k$ blocks, the same pair of live preferences can have any of the $2k+1$ differences from $-k$ to $k$. Live width never exceeds eight.

For every such difference $d$, assign the remaining $k$ blocks so their difference is $-d$. This continuation gives equality for $d$ and disagreement for every other prefix difference. Any state partition preserving each individual prefix's answer under every continuation therefore needs at least $2k+1$ classes at this seam. The minimum-witness search still needs at most two retained prefixes per live signature. The bound is on continuation equivalence classes. It gives no lower bound on the size of an arbitrary encoding.

| Terminals | Live width | Pointwise classes at one neutral seam | Peak rows, full search | Peak rows, two-record search |
| ---: | ---: | ---: | ---: | ---: |
| 24 | 8 | 7 | 464 | 96 |
| 40 | 8 | 11 | 848 | 96 |
| 64 | 8 | 17 | 1,424 | 96 |

The native checker recomputes the two whole-tree cut values for 459 combinations of prefix and suffix assignments. The two searches return the same two-terminal witness at each size. The row counts cover the entire search, whereas the class counts refer to one seam and one live signature. [Separation checker](independent_separation.py) · [Comparison](expected.json)

## Evidence and scope

An internal research agent produced the construction and refinement. Independent verification reproduced the minimum and original answers on 13 development cases and seven separate fixtures held back until the candidate was frozen. The same search also handled modular threshold circuits with their own native evaluators. The circuit adapter has zero running difference, so it checks the shared search interface and composition without testing a pruning gain in that domain.

The two-record rule is the singleton case of a minimum-weight representative family against one forbidden element. The contribution here is the explicit fixed-width tree family and the checked separation between pointwise continuation equivalence and minimum-witness search. The small development run used about 0.103 CPU seconds for full search and 0.111 for the refinement, excluding costs outside the search phase. The measured reduction is in state counts. This research note has not received external peer review. [Representative families](https://arxiv.org/abs/1304.4626) · [Related exact terminal-cut representations](https://arxiv.org/abs/1207.6246)

Run the standard-library verifier from the repository root with Python 3.13. It checks both search variants against native enumeration on the two finite fixture suites, the false-equality example, and the fixed-width tree family.

```sh
python3.13 -B studies/geometry-of-observability/verify.py
```
