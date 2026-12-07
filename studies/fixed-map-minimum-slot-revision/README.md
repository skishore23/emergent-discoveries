# Minimum changed slots in an orientable map

Suppose a map operator needs to remove three legs from one vertex and add three to another. Every face perimeter and every other vertex degree must stay fixed. Legs sit in named slots after the original darts. The operator knows the rotation, the edge mates, the integer limits and the incumbent count in each slot. The cost is one per slot changed, regardless of the number of legs in that slot.

In a checked example, three separate routes meet the three face obligations and change ten slots. A shared route meets the same obligations and changes eight. It uses one shared entrance slot, three membership slots, three collector slots and one final transfer slot. The exact native control verifies that eight is the minimum. The verifier inserts each leg into the proposed rotation and walks all the faces to check the original perimeters.

## The result

For one unit, a shortest path in the incumbent's directed residual vertex–face graph gives the exact minimum number of changed slots. Every feasible original revision supports such a path, and a shortest path lifts to an original revision. Transfers of arbitrary integral amounts remain feasible exactly when the residual capacities can carry the transfer. Minimizing the number of changed slots for such a transfer is strongly NP-complete, even with just two changed vertex degrees. The map is fixed during each revision, and the family permits arbitrary genus.

The hardness proof converts a Set Cover instance on \(m\) elements into an original map. Each residual incidence has a named slot, and each feasible native revision decodes a cover. If \(\tau\) is the minimum cover size, the optimal support is \(2m+1+\tau\). A minimum cover lifts to native integer counts. Uncovered instances are infeasible. The complete proof explains where the same transportation representation supports both results. [Proof](PROOF.md)

The result distinguishes finding an exact reconstruction from minimizing how many parts of the incumbent change. It applies to original integer margins whenever a fixed orientable rotation and named insertion slots model the task. Restricting the genus or changing the edit cost gives a different problem.

## Independent checks

The 26 frozen cases include 12 direct rotations, six transfers on one fixed map with parallel slots, and eight Set Cover reductions. The separate exact integer control agreed on all 17 optimal and nine infeasible cases. It checked all 17 returned count vectors through explicit original rotation expansion. Eight separate generated reduction maps matched optimal covers, and their native optima decoded and lifted back. An additional uncovered-universe case gave a valid cut. Three malformed inputs and four corrupted cut or distance certificates were rejected. [Frozen review](freeze-review.json) · [Summary](heldout-summary.json) · [Full results](verification.json)

Ordinary shortest paths, exact fixed-charge flow and the specialized Set Cover solver explain the comparison outcomes. The check establishes the native theorem and witness transport. Relative runtime, mathematical priority and cumulative discovery advantage remain open.

## Reproduce

Use Python 3.13 for the pinned replay and install the exact independent solver version.

```sh
python3.13 -m pip install z3-solver==4.16.0.0
cd studies/fixed-map-minimum-slot-revision
python3.13 -B native_score.py --candidate map_revision.py --packet frozen-packet.json
```

The solver itself uses only the Python standard library. The score command prints every checked revision or certificate. The generator, seed and limits are recorded with the study. [Candidate](map_revision.py) · [Original-domain verifier](native_oracle.py) · [Packet](frozen-packet.json)

## Related work

Hajiaghayi, Khandekar, Kortsarz and Nutov study the underlying single-source, single-sink fixed-cost flow objective. Even, Kortsarz and Slany study minimum edge-cost flow and its relation to Steiner problems. Zvonkin describes the permutation encoding of incidence in hypermaps. The proof here uses these established tools to give the exact named-slot objective and its bidirectional witness transport. [Fixed Cost k-Flow](https://sites.rutgers.edu/guy-kortsarz/wp-content/uploads/sites/855/2022/07/On-the-Fixed-Cost-kFlow-Problem-and-related.pdf) · [Fixed cost flows](https://doi.org/10.1145/1077464.1077470) · [Permutation models](https://www.labri.fr/perso/zvonkin/Research/mega.pdf)
