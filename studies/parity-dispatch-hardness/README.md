# The complexity of universal parity dispatch

Suppose three locations are connected in a triangle with two opposite named arcs of capacity one on each edge. Every location has zero supply. The all-zero dispatch is feasible. To get a different parity report, put a one on each of the three arcs directed *toward* one shore from the other when constructing a cut, then use the original off-cut arcs to correct parity. For a singleton shore in this triangle there are two crossing edges. Both incoming crossing bits can be one and both outgoing crossing bits zero. A single off-cut bit makes the parity report locally consistent. Those rounded bounds force two incoming units and zero outgoing units at the singleton. Its exact cut margin is −2, so the report has no integer dispatch.

An optimizer sees the original arc bounds and zero supplies. The verifier receives the named bits and cut, checks conservation modulo two and recomputes the rounded cut margin. The broader comparison also checks capacities of three.

## Exact hardness boundary

Universal parity realization asks whether every locally conserved report agrees with some bounded integral dispatch. It is coNP-complete even on a connected simple bipartite graph with even degrees, when every edge gives two opposite named arcs of equal capacity one or three. The capacity-one edges form a matching and the capacity-three edges are connected. The all-zero dispatch is feasible in every constructed instance.

With even degrees, a worst report for any specified cut can always be completed by parity changes on off-cut edges at zero cost. A crossing edge contributes its capacity minus two to the resulting worst margin. Odd degree can defeat this equality. In a single undirected edge with two opposite unit arcs, both locally conserved reports lift, and the true minimum margin is zero where the signed contribution is −1.

A MAX-CUT instance with maximum cut size \(M\) and threshold \(K\) yields a dispatch network with global minimum margin \(2\min(0,K-1-M)\). A maximum cut of size at least \(K\) gives an original negative disclosure and cut. Every original negative disclosure projects through the cut to a source cut of size at least \(K\). The proof checks polynomial construction size, zero ties, and both directions. [Proof](PROOF.md)

The reduction locates the hardness in choosing the cut even if obtaining its worst disclosure takes linear work. Lifting one specified disclosure remains an ordinary integral flow problem. Signed-cut hardness is established. The present consequence transfers it to the stated original parity decision with exact bounded-arc certificates. [Signed-cut background](https://people.csail.mit.edu/karger/Papers/lincut.pdf#page=2) · [Parity-disclosure theorem](../parity-dispatch-saturation/README.md)

## Independent checks and limits

The frozen review checked 13 native network configurations, including 444 exact fixed-cut margins, and certified 11 source-to-dispatch threshold reductions. It checked 43,904 local path placements, examined 1,920 core cuts and replayed ten original negative witnesses. One trivial MAX-CUT threshold was outside the reduction's input range. The coordinator's original runner also processed two expansions larger than the frozen 2,000-vertex limit. Their raw outputs are retained and excluded from certification. The bounded replay below skips both expansions before constructing them. Relative runtime and research-procedure advantage remain open. [Frozen review](freeze-review.json) · [Certified summary](heldout-summary.json) · [Raw verification](verification.json)

## Reproduce

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/parity-dispatch-hardness
python3.13 -B replay_with_frozen_limit.py
```

The candidate itself uses the standard library. `signed_dispatch.py` exposes the MAX-CUT reduction and the named cut certificate. The independent original-arc and source optimizers use Z3.
