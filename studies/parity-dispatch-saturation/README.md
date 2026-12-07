# When parity disclosures determine feasible dispatches

Suppose two named arcs each carry at most one unit from A to B. Both locations require zero net supply. Sending zero units on both arcs meets the request. The report “both amounts are odd” also satisfies conservation modulo two at each location. Yet the report forces one unit on each arc, sending two net units into B. The cut at B certifies that the report has no original lift. Reversing the direction of one arc makes both locally consistent reports liftable.

The dispatcher knows the directed arcs, integer bounds and exact supplies. A disclosure specifies the low bit of each named amount. The verifier checks each returned integer amount or directly evaluates the failed cut against the amounts that could realize those bits.

## Exact saturation test

On each arc, round the original lower and upper limits inward to integers with the disclosed parity. Subtract the rounded lower amount and divide the remaining flow by two. This gives an ordinary bounded integral circulation. Feasibility can then be checked using directed cuts.

For a specified cut, the worst slack over *all* locally consistent disclosures is the value of one minimum parity join plus an explicit offset. Complementing coordinates with negative coefficients leaves nonnegative weights and an updated set of odd vertices. Solving the join and undoing the complement produces the original bits witnessing the minimum. This gives a necessary and sufficient universal test when the total supply is zero. Empty disclosure spaces and nonzero total balance are checked separately. [Proof and algorithms](PROOF.md)

The outer cut enumeration can be exponential. The reference uses shortest paths and subset pairing for each parity join. Standard weighted perfect matching supplies a polynomial per-cut implementation. When the binary cycle dimension is small, exact disclosure enumeration and bounded circulation provide another ordinary control. [Circulation theorem](https://www.math.ucdavis.edu/~saito/data/digraphs/bang-jensen-gutin_digraph-book.pdf#page=178) · [Minimum parity joins](https://ir.cwi.nl/pub/10149/10149D.pdf#page=30)

The proof also characterizes saturation on graphs with edge-disjoint undirected cycles. Given one feasible dispatch, each cycle independently supplies an integer interval of adjustments. Universal liftability holds exactly when every interval contains both parities. With unit-width arcs, a theta subgraph prevents saturation. Thus in that unit-width case the cycle criterion also gives a necessary structural restriction. [Cactus and theta proof](PROOF.md)

## Independent checks

The frozen check compared 30 small signed networks, 462 cut minima, 139 named disclosures and 74 original lifts against literal original enumerations. Fourteen networks admitted a dispatch but failed to lift at least one locally consistent report. Two separate symmetric networks were checked with an Euler-tour construction. The larger has \(2^{49}\) locally consistent disclosures, and the independent construction proves liftability for all of them. The replay additionally checks eight named witnesses for that network. [Frozen review](freeze-review.json) · [Summary](heldout-summary.json) · [Verification results](verification.json)

This establishes an exact decision and witness rule in the original integer model. Relative speed, mathematical priority and research-procedure advantage remain open.

## Reproduce

```sh
cd studies/parity-dispatch-saturation
python3.13 -B parity_score.py --candidate parity_dispatch.py --packet frozen-packet.json
python3.13 -B verify_dispatch.py
```

The programs use the Python 3.13 standard library. Each input arc is a named row containing its tail, head, lower bound and upper bound. The original sign convention is net outflow minus inflow.
