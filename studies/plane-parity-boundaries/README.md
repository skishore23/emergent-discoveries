# Plane boundaries and exact parity dispatch

In a tree with unit-capacity arcs in both directions, all locally conserved parity reports can be realized. A report can choose the two bits of each original edge independently, subject to the two bits agreeing. Sending the same amount both ways gives the original integer lift. In a unit-capacity triangle, a report can pass local parity and still force two units to enter one vertex with none leaving. The ordinary signed minimum cut is −2 in both of the matched examples.

The verifier knows the original named capacities and the supplied plane rotation. It checks whether the parity report can be lifted to an exact integer circulation on those same arcs. On a failure witness it verifies conservation modulo two and computes the adjusted capacity of the named cut.

## Exact joint boundary correction

On a supplied spherical embedding, let the boundary of a primal shore be the directed edges it selects in the dual. An outgoing crossing arc contributes its original upper bound minus two to the signed boundary weight. The exact minimum original cut margin across admissible disclosures is

\[
\text{signed boundary weight} + \text{minimum number of boundary edges to delete to make it bipartite}.
\]

This works with odd degrees, separately named parallel arcs and asymmetric positive odd capacities. A maximizing dual coloring gives a constructive original bit witness. In particular, a simple directed dual circuit of length \(k\) has correction \(k\bmod 2\). Universal liftability holds exactly when no such circuit has a negative corrected margin. Loops and digons on distinct edges are included. A circuit giving a negative result lifts to one original cut and its obstructing report. [Proof](PROOF.md)

The correction for a whole boundary can exceed the sum of the corrections for a circuit decomposition. In one held-out boundary, an even digon and an even six-edge circuit separately have zero correction. Their union requires two deletions. The signed margin of −8 becomes an exact original margin of −6. Simple circuits determine the decision about whether a negative margin exists. A native bond control gives the same decision, and a single circuit can miss the numerical minimum. [Original witnesses](original-witnesses-01.json)

## Independent checks

The frozen replay verified 12 plane cases and rejected one nonspherical rotation. It checked 200 original shore minima and replayed 154 named simple-circuit witnesses. A matched tree and triangle give native optima zero and −2 at the same signed optimum. The ordinary exact native bond control agreed with every decision. No algorithmic speedup or comparative discovery advantage has been established. [Frozen review](freeze-review.json) · [Summary](heldout-summary.json) · [Full replay](verification.json)

## Reproduce

Use Python 3.13. The resource wrapper supplies the CPU limit and monitors process memory.

```sh
cd studies/plane-parity-boundaries
python3.13 -B local_guard.py python3.13 -B plane_score.py --candidate replay-01.py --packet frozen-packet.json
python3.13 -B local_guard.py python3.13 -B replay-01.py
```

The ordinary comparators include bounded circulation, parity joins on the shore quotient, and the signed planar cut problem under its actual input conditions. [Parity-dispatch study](../parity-dispatch-saturation/README.md) · [Planar weighted cuts](https://arxiv.org/abs/2606.28478)
