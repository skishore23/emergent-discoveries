# How many shipment plans can become cheapest?

Two suppliers ship three and five units to four customers who each need two units. Every lane carries at most two units. A contingency can close a lane or require it to run at capacity. The feasible shipments have twelve extreme plans. Whatever exact per-unit prices the operator starts with, with ties broken by the original shipment vector, exactly six plans can become cheapest under at most one requirement. Two requirements expose eleven plans and three expose all twelve. Every winner is a shipment of whole units on the original lanes. [Frozen examples](frozen-packet.json)

## The combined theorem

Let P be a nonempty simple shipment polytope in its relative dimension d. Each named lane endpoint must define a facet, an impossible condition, or a condition that holds throughout P. Several endpoints may define the same facet. Let f_j count its nonempty faces of codimension j and set

```text
h(z) = sum from j=0 to d of f_j z^j (1 − z)^(d − j).
```

For every exact linear price order with the fixed lexicographic tie break, the number of distinct optimal whole-unit shipments under at most k endpoint requirements is the sum of h_i for i from zero through min(k,d). The same number is the sharp universal capacity for arbitrary ranked lists of extreme shipments. A sublist of at most that size preserves the original first accepting identity for any such weighted list. A vertex needs exactly as many requirements to become optimal as it has improving incident edges in the tie-broken price order. [Proof](proof.md)

The proof uses both parts of the representation. Faces preserve the exact optimization objective and the transportation incidence matrix gives a whole-unit vertex for every feasible face. At a simple vertex, one incident facet blocks one edge direction. Counting faces by their minimum vertex gives the h-vector formula. For arbitrary ranked lists, polynomial evaluations with the same acceptance pattern give the matching dimension bound and retain original candidate IDs.

## Where the same ideas apply

The spanning-tree contingency theorem uses an analogous support representation on tree complements. The one-round permutation construction shares the transportation lift. In the twelve-station example, independently enumerating all 100 anchored placements gives seven feasible originals. Five can become optimal under one gap requirement, with their actual stations and named swaps recovered. In the paired-quota example, the face calculation survives but the selected fractional vertex has no whole-unit original. The earlier Latin and paired-cut results share the representative-set argument. Their specific classification and the sequential swap-count theorem use additional structure. [Spanning-tree capacity](../spanning-tree-failure-capacity/README.md) · [Original station witnesses](station-transfer-results.json) · [Quota saturation](../dispatch-quota-refinement/README.md)

The endpoint condition matters even for a simple integral polytope. Send one unit over three parallel unit-capacity lanes. Fully booking a lane singles out a vertex of the triangle and can make any of its three plans win with one requirement. The facet-only h-vector would give two. The implementation refuses this input under the theorem's scope.

## Independent verification

The frozen generator produced 20 configurations. All 17 admitted cases agreed with direct original enumeration and exact NetworkX network simplex on each of 1,178 price-order queries. Independent replay checked 1,178 arbitrary-list first-winner identities and 89 minimum-exposure certificates. Two configurations violated the structural assumptions and one was infeasible. The verifier rejected 69 answer mutations and seven malformed or over-limit inputs. The freeze's prose count was 19. The pinned generator and all 20 cases remained intact. [Verification summary](heldout-summary.json)

Ordinary linear orientation or shelling already explains the face counts, and ordinary exact flow recovers each original winner. The contribution is the joint theorem and its sharp native capacity prediction. The reference solver enumerates vertices and makes no measured speed, learning or research-procedure claim. [Line shelling](https://journals.msp.org/mscand/article/view/2310) · [Transportation polytope geometry](https://arxiv.org/abs/1307.0124) · [Weighted representative families](https://arxiv.org/abs/1304.4626)

## Reproduce

The solver uses the Python standard library and reads JSON on standard input. The full independent replay uses Python 3.12 or later, NetworkX 3.7 and SymPy 1.14.0. Run from this directory.

```sh
scratch=$(mktemp -d)
python3 -B shipment_cases.py "$scratch/packet.json"
python3 -B shipment_score.py shipment.py "$scratch/packet.json" "$scratch/verification.json"
python3 -B station_transfer_audit.py
```

You can pass `frozen-packet.json` directly to the verifier. [Input and output schema](schema.md) · [Development revisions](revisions-v1.md)
