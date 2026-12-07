# When station-ring repair is a surface-embedding problem

Take three required rings and give each pair one original pair of opposite successor slots. There are six stations. A legal move exchanges two current successors at editable stations. The operator knows the original successor array, each station's required ring and its write flag. The goal is one cycle on each ring.

For the three-ring triangle, reversing the three opposing pairs and then joining within each ring uses six swaps. The actual optimum is four swaps and changes all six slots. The verifier observes the original swaps, checks every protected slot and walks the three returned rings. The same input represents a triangle with a genus-zero embedding. Its optimum is also \(3+3-2=4\), using the number of edges and vertices.

## Three exact results

- **Minimum support.** With any number of required rings, retain every original cross-ring outgoing slot and one chosen editable slot from each monochromatic original cycle that must merge. If a repair exists, every feasible endpoint can be projected to that support without increasing swap distance. Every valid choice of the editable anchors works. Thus one original repair attains both objectives.
- **Forests.** Suppose each pair of adjacent rings has one original cross-ring successor in each direction and the undirected ring graph is a forest. Reverse the opposing slots. If the result has \(k_v\) provisional cycles in ring \(v\), the exact minimum is the number of forest edges plus \(\sum_v(k_v-1)\) swaps. Opposite slot identities and provisional cycles give an original lower certificate. This case has a linear construction in the standard dictionary lookup model.
- **Genus.** For the connected paired-edge construction, with \(e\) graph edges and \(v\) ring names, the exact swap minimum is \(e+v-2+2g_{\min}\), where \(g_{\min}\) is the ordinary minimum orientable genus of the graph. Optimal rotations and native optimal repairs transport in both directions. For \(K_{3,3}\), genus one predicts \(9+6-2+2=15\) swaps on 18 stations.

The proof derives a separate Euler expression for a specified correction on general simple bidirected inputs. Minimizing that expression when the provisional ring cycles are arbitrary remains a different optimization problem. The general paired-edge subclass already inherits NP-completeness from minimum graph genus. [Proof](PROOF.md) · [Thomassen's genus result](https://people.scs.carleton.ca/~kranakis/ROUTING/Papers/np-complete-genus.pdf)

## Independent checks

The frozen replay checked 40 original decisions, including 30 optima and ten write-protection obstructions. It verified 50 endpoint projections, 12 forest optimality certificates and 102 split ribbon evaluations. On five paired-edge graphs, the published PAGE solver returned optimal rotations. Lifting them produced valid native swaps and the same exact optimum as direct original endpoint enumeration. These checks establish the exact transport and its scope. Relative performance and cumulative discovery advantage remain open. [Frozen review](freeze-review.json) · [Summary](heldout-summary.json) · [PAGE witness replay](page-verification.json)

The earlier two-ring theorem allows arbitrary numbers of opposite crossings between two rings. The forest result allows many ring names with one crossing in each direction per adjacent pair. The genus result identifies how cycles can lower the swap cost through a global rotation. [Two-ring theorem](../two-assigned-ring-repair/README.md)

## Reproduce

The primary native check uses the Python 3.13 standard library. The separately frozen PAGE cross-check uses the published `graph-genus` package.

```sh
cd studies/ring-repair-and-graph-genus
python3.13 -B forest_score.py --candidate ring_repair.py --packet frozen-packet.json
python3.13 -B audit_ring_repair.py
python3.13 -m pip install graph-genus==0.1.4
python3.13 -B page_control.py --packet frozen-packet.json
```

The native checker counts exact costs and verifies original edits. PAGE solves the ordinary graph-embedding problem and provides the rotation used for the native lift. [PAGE paper](https://arxiv.org/abs/2411.07347) · [PAGE source](https://github.com/SanderGi/Genus)
