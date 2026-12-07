# Exact assignment penalty levels

Five workers must fill five roles. The diagonal assignment costs zero. There are two ways to swap worker zero with another worker, each costing one. The swaps compete for worker zero and cannot both be used. A separate pair can swap at cost three. The original named perfect matchings therefore have costs 0, 1, 3, and 4. There is no exact cost-two assignment.

The solver knows every allowed named record and its signed integer price. It first finds an optimal original assignment. The verifier checks that assignment and its reduced-cost certificate, then checks exact penalty decisions against the original record equations. The theorem explains the missing level of two as a capacity bottleneck in the zero-price routes available to complete two positive-cost edits. [Proof](PROOF.md)

## The representation theorem

Let the paid arcs be those with positive reduced residual cost. For a requested penalty at most K, select paid arcs at that exact cost. Their combined imbalance must be carried by the zero-price network. The total amount needing transport is at most K. Thus the complete profile of outgoing terminal cuts, with each value capped at K, suffices to decide all such repairs. Passing the profile test yields an integral route on named original arcs. Applying that route and the paid arcs gives an original perfect matching.

Two directed networks with the same named terminals realize exactly the same integral demands of mass at most K precisely when these capped profiles agree. Each profile value is recovered by maximizing how much any bounded demand can send from a terminal set to its complement. The zero-price region can be replaced by one conserved vertex exactly when every nontrivial terminal cut reaches K. Original arcs remain available to recover named witnesses.

The held-out four-terminal pair gives a distinction that singleton reachability and pairwise routing miss. Each ordered pair can send one unit in both networks. A demand of one unit from each of two suppliers to two different receivers fails through a shared capacity-one arc and passes with capacity two. Subdividing or splitting the latter arc preserves every bounded demand in the registered test.

## Independent evidence

The independent replay covers 19 original assignment instances, including two infeasible ones, 119 exact levels and 124 named matching witnesses across two algorithms. It checks 99 directed terminal cut entries, 298 bounded demands, 134 native route lifts and four guard refusals. The exact Boolean and complete original assignment controls agree throughout. Pooling the paid choices and running ordinary cached max-flow also agrees. It uses 204 max-flow calls against 3,619 for the explicit profile including its construction and native lifts. These cases establish exact transport and its limitations. Comparative speed, research-procedure advantage and mathematical priority remain open. [Summary](heldout-summary.json) · [Full replay](verification.json)

The terminal-flow characterization and thresholded cut profiles have established antecedents. This study connects those ideas to exact assignment penalties with an original decoder and shows why a unit algebraic lift or individually feasible routing does not settle joint feasibility. [Computing Mimicking Networks](https://doi.org/10.1007/s004539910003) · [Connectivity-parameterized mimicking networks](https://arxiv.org/abs/1910.10665) · [Exact Matching survey](https://arxiv.org/abs/2203.13899)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/assignment-penalty-levels
python3.13 -B assignment_score.py --candidate solver.py --packet frozen-packet.json
```

The exact original solver and the independent score use Z3. The candidate and cached-flow control use the Python standard library. See the registered grouped inputs, rules and resource limits in the [freeze review](freeze-review.json).
