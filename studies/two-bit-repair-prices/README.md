# Exact limits of separate binary repair prices

Four labelled sites form a complete graph. Three sites need repairs 01, 10, and 11, respectively. The fourth needs zero. Each occupied edge pays its tariff once. Set the three terminal edges to tariff 2. When the fourth site's three spokes cost 1, the exact joint optimum is 3. When the spokes cost 4, it is 4. Each of the three binary projections of the two-bit problem still has optimum 2. It can report the same single named terminal edge in both cases.

The current solver knows the whole graph, each named edge tariff and the original XOR requirement at every site. It returns a current on every original edge. The verifier recomputes the vertex XOR and the occupied-edge bill. Separate binary summaries tell us how much each projected repair costs. They leave the price of sharing original edges unresolved.

## The interval is sharp

Write the three exact binary prices in increasing order as (a,b,c). The joint optimum lies in ([(a+b+c)/2, a+b]). Each nonzero edge appears in exactly two binary projections, giving the lower bound. Any two projections determine a valid two-bit current edge by edge, giving the upper bound by choosing the two cheapest. The ratio between the bounds is at most (4/3) and can attain it.

For any positive strict rational triangle triple, every rational number in the interval occurs on the same labelled four-site graph. Keep the three terminal tariffs and a common set of binary optimum witnesses fixed. Vary the spokes to the fourth site. The exact joint price is the three-terminal Steiner cost and changes even though the binary prices do not. More generally the exact original solver partitions defects into zero-XOR blocks and reconstructs each block's current on named Steiner trees. [Proof](PROOF.md)

On a sphere, preferred two-bit offsets between original sites give defects on the faces. A valid repair in the dual removes their face XOR. Integrating the corrected offsets along an original spanning tree reconstructs the anchored site assignment. The verifier checks the original offsets and charges on named primal edges. A higher-genus rotation needs extra constraints.

## Independent evidence

The frozen replay covers 29 original current cases, five spherical phase cases, two rotation refusals and 102 exact binary optima. It makes 30 direct native enumerations and rejects 34 corrupted witnesses. Sixteen strict-triangle cases verify unchanged projections at interval endpoints and interior points. On both refused rotations, ordinary original phase optimization still gives a feasible answer.

The established ingredients include binary (T)-joins, exact Steiner optimization and proper constrained forests. Whole-input exact solvers agree throughout the checked scope. The distinction is between the prices conveyed by the specified interface and the joint native decision. Novelty and comparative discovery advantage remain open. [Constrained forests](https://doi.org/10.1137/S0097539793242618) · [Steiner tree algorithm](https://doi.org/10.1002/net.3230010302) · [T-join foundations](https://doi.org/10.1007/BF01580113)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/two-bit-repair-prices
python3.13 -B repair_score.py --candidate-dir . --packet frozen-packet.json
```

The candidate uses the Python standard library. The independent replay uses Z3 and complete enumeration of original small cases. [Freeze](freeze-review.json) · [Summary](heldout-summary.json) · [Full checks](verification.json)
