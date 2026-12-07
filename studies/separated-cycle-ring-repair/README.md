# Minimum ring repair with separated graph cycles

Two station layouts have the same four-ring square, the same attached leaf ring and ten original crossing slots. Reversing every opposite pair produces the same number of provisional cycles in each ring in both layouts. Only the placement of two named tails changes. At the ring where the leaf attaches, the tails belonging to the square lie on separate provisional cycles in one layout and on the same provisional cycle in the other.

The first layout takes seven swaps and the second nine. Both optima must change all ten original crossing slots. The optimizer sees the original successors, assigned rings and editable flags. The verifier applies each reported swap to the actual original station slots and follows the final rings.

## Exact cost and scope

Assume each adjacent pair of rings has exactly one original crossing in each direction. Reverse all opposite pairs to obtain the provisional cycles. Let \(e\) be the edge count and \(k_v\) the provisional cycle count at ring \(v\). If the original graph's simple cycles are pairwise vertex-disjoint, the exact minimum is

\[
e+\sum_v(k_v-1)-2m,
\]

where \(m\) counts the graph cycles whose two incident tails at every ring lie on different provisional cycles. A minimum repair can use any prescribed editable anchor on each proper monochromatic original cycle, together with the compulsory crossing slots. The proof gives a linear-time construction with indexed ring labels and expected linear time with hash-based labels. The returned swaps use the original names. [Proof](PROOF.md)

The sum of provisional cycle counts, or even the entire plain graph with those counts, cannot predict the optimum. In the exact algorithm the local placement of the two tails determines whether a graph cycle saves two swaps. Standard bridge decomposition separates the independent cyclic blocks and retains the marks needed to compute this contribution.

Cycles that share a ring introduce interactions. In a verified shared-ring example the formula would predict seven, but the true optimum is nine. Development examples also show failure in the opposite direction. The solver checks the separation condition before reporting an optimum. [Development counterexamples](development-01.json)

## Independent checks

The held-out replay verified 18 original configurations, including nine optima, seven native infeasibility witnesses and two outside-scope decisions. The verifier reconstructed the mark certificates and checked 84 original swaps plus the alternative-anchor schedules. It compared the results with exact endpoint enumeration on the original station labels. The earlier graph-genus result remains exact in its paired-edge domain. The present rule uses information beyond what the plain graph carries. No relative running-time or research-procedure advantage was established. [Frozen review](freeze-review.json) · [Summary](heldout-summary.json) · [Full verification](verification.json) · [Genus study](../ring-repair-and-graph-genus/README.md)

## Reproduce

```sh
cd studies/separated-cycle-ring-repair
python3.13 -B separated_score.py --candidate repair.py --packet frozen-packet.json
python3.13 -B audit.py
```

The solver and both checks use the Python 3.13 standard library. The solver accepts a JSON object with `successor`, `ring`, and `editable` arrays and optional prescribed `anchors`. The reported optimum includes named swaps and an independently checkable certificate.
