# One-round calibration repair and connected map realization

Two channels observe six named stations. The first channel reports `[0,1,2,3,4,5]` and the second reports `[1,2,0,4,5,3]`. Every station may participate in at most one swap, so the swaps can all happen in a single round. The goal is an additive calibration with offset difference of order two. The solver and independent checker receive the same arrays and swap budget. [Worked input](data/worked-repair.json)

The solver represents the second channel relative to the first as two length-three cycles. It chooses six endpoints, pairs them, and checks the possible cycle lengths after those exchanges. It returns swaps `(0,3)`, `(1,5)`, and `(2,4)` and repaired readings `[4,3,5,1,0,2]`. The independent checker applies the swaps to the original second array. It verifies offsets 0 and 3 modulo 6 and station coordinates `[0,1,2,4,3,5]`. A direct search over named disjoint swaps confirms three is optimal. With original cycle lengths 3 and 5, four sequential swaps suffice, while every single-round budget is infeasible. [Development replays](data/development-audit.json)

## The representation

Choose the endpoints of the swaps and keep their cyclic order on each touched original cycle. Pair the endpoints and follow the resulting compressed cycles. Each segment between consecutive endpoints has a positive integer length and contributes to exactly one original cycle and one repaired cycle. Subtract one from every gap. The remaining lengths form an integral transportation problem with original-cycle supplies and repaired-cycle demands. A feasible flow restores the segment lengths and tells the solver exactly which named stations to swap.

For an explicit input, the station arrays require a linear scan in expected dictionary operations on bounded-sized labels. Once the cycle histogram is available, the search takes 2^O(k log(k+2)) times a polynomial in the bit length of the station count, where k is the swap budget. The compact answer uses only the selected endpoints and their gap lengths. Expanding it to all original coordinates takes output-sized work. [Proof and guard conditions](PROOF.md) · [Executable](one_round.py)

## Transfer to map realization

A connected orientable combinatorial map specifies how darts rotate around vertices and which pairs make ordinary edges. An unpaired dart is a leg. Each leg counts once in its vertex degree and once in its face perimeter. When the map has at least one ordinary edge, deleting its legs retains the vertex and face cycles on the ordinary darts. The same transportation problem decides how many legs to insert at each position. The solver reconstructs the full map, whose face walks are checked independently.

For two ordinary edges, vertex degrees 3 and 5, and face perimeters 4 and 4, the executable produces a connected genus-zero map with four legs. The verifier walks both faces and checks the original vertex degrees and edge count. Arbitrary perimeters are assigned to the compressed face cycles within the same fixed-parameter bound in the number of ordinary edges. [Worked map input](data/worked-map.json) · [Proof and inverse](PROOF.md)

## Independent verification and controls

The frozen evaluation passed 88 original and compact decisions, including 37 named repair cases, 21 expanded maps, and 30 compact cases with lengths up to 212 digits. It checked 56 feasible witnesses, rejected 56 tampered witnesses, and rejected six out-of-scope inputs. The original-space checks visited more than 306,000 named matchings for repair and 13,000 for maps. The worker's development audit separately compared the class-product and involution specializations with native search. [Frozen cases](data/frozen-packet.json) · [Decisions and timings](data/heldout-summary.json)

The equally informed ordinary control uses the same established rotation-system representation with conventional flow on deduplicated vertex–face adjacency. It has the same parameter dependence. Across the frozen warm streams, ordinary topology reuse, Hall filtering, and exact summary caching used about 0.77× the candidate's aggregate median solve-and-check CPU. The cold erasure arm substituted exact gap allocation on explicit inputs and was close in aggregate CPU to the corresponding candidate runs. The fixed-parameter theorem and native transfer passed. Comparative and causal advantage remain unestablished. [Raw matched runs](data/verification.jsonl)

## Reproduce

From the repository root, using Python 3.10 or later.

```sh
cd studies/round-repair-and-maps
python3 -B one_round.py repair < data/worked-repair.json
python3 -B one_round.py map < data/worked-map.json
work=$(mktemp -d)
python3 -B round_cases.py "$work/packet.json"
python3 -B round_eval.py . "$work/packet.json" "$work/replay.jsonl"
```

The replay uses standard Python, a POSIX subprocess, and a host process RSS check. It reports process time and reruns the candidate and ordinary controls. The frozen timed runs were collected on macOS. Timing will vary across hosts.

Permutation-map correspondence, fixed darts, face walks, and the alternating path characterization for products of two involutions are established. This study combines them with bounded swap support, integral transportation, and exact original answer reconstruction. Priority for the specific algorithm remains open. [Map correspondence](https://arxiv.org/abs/1407.7568) · [Maps and self-opposite darts](https://pagesperso.g-scop.grenoble-inp.fr/~lazarusf/Enseignement/surfaceTopology.pdf) · [Products of involutions](https://arxiv.org/abs/1202.5319)
