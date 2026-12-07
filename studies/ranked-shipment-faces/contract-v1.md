# Contract 1 · Ranked shipment plans under lane endpoint requirements

## 1. Origin

The spanning-tree archive uses filtered support evaluations to preserve first winners over native witnesses. The quota archive identifies lattice obstructions to reconstruction at bounded-slice vertices. They meet in the same original decision when imposing lane endpoints cuts faces of a shipment polytope, introducing no new vertices. The prediction specifies which whole-unit plans actual prices select and the minimum number of endpoint requirements selecting them.

## 2. Native semantics

Suppliers and customers have integer margins. Named lanes have finite nonnegative integral capacities, with distinct parallel lanes allowed. A native plan assigns whole units to lanes, meets margins and respects capacities. A scenario contains at most k endpoint clauses, each closing a named lane or requiring it fully booked. Its winner minimizes exact rational per-unit cost with lexicographic lane-vector ties. A separately typed policy supplies an arbitrary weighted subfamily of extreme plans with input-order ties and asks to preserve first original identity. Only the second problem restricts candidates to extreme plans.

Require nonempty P to be simple in its affine hull. Every nonempty proper endpoint locus must be a facet. Constant clauses replay literally, and duplicate facets count once in face statistics. Each facet has a native clause since the bounds define P. The geometric theorem extends to bounded integer equality systems with accessible facet clauses. Dimension zero has capacity one.

## 3. Testable predictions

Let d be relative dimension and f_j count codimension j nonempty faces. Put h(z) = sum over j=0..d of f_j z^j(1-z)^(d-j). Maximum productive length over ranked extreme-plan subfamilies and orders equals the h-prefix through min(k,d). Any weighted subfamily has an equally small original representative family preserving every scenario winner's identity.

For every exact price with lexicographic ties, the number of distinct minimizing native plans across feasible scenarios of size at most k equals that prefix when all vertices are integral. For each vertex the minimum requirement budget equals its number s of earlier adjacent vertices. A sufficiently small rational perturbation realizes the tie order on the finite native box. At a simple vertex, each incident facet blocks exactly one incident edge. A vertex without a descending edge in a face is the unique minimizer on it. Hence f_j=sum_v binom(d-s(v),d-j) by counting faces by their minima, and h(z)=sum_v z^s(v). Price order provides a matching ranked-list lower construction.

For the arbitrary-order upper bound take the simplicial boundary of the relative polar. Its facets are vertex incidence sets of P. The relative normals give invertible minors on those sets. A generic rational RHS yields support-faithful points by solving these minors. Filtered squarefree clause evaluations have dimension at most the h-prefix by the spanning-tree face-ring reduction, using polytopal shellability. Decode each auxiliary point by its incident facet set to the named plan. The auxiliary coordinates are independent of the shipment units.

Vertex integrality is necessary and sufficient to return vertex-optimal whole-unit plans for all rational prices and all feasible scenarios including the empty one. A fractional vertex is exposed by a rational price. Conversely the scenario is a face and lexicographic optimization selects a vertex. The quota archive gives saturated independent column supports as the uniform integrality criterion across integral RHS and bounds. Shipment incidence is TU. The support algebra still operates if native lift fails.

## 4. Worked example and disproofs

Complete two-supplier three-customer transportation with supplies (3,3), demands (2,2,2), capacities two has first row (x,y,z) in [0,2]^3 summing to three and second row (2-x,2-y,2-z). The six vertices are permutations of (0,1,2); endpoint clauses are paired duplicates across rows. The h-vector is (1,4,1). At cost x+2y+4z the empty scenario gives (2,1,0) and clauses x=0, y=0, z=2, y=2 give (0,2,1), (2,0,1), (1,0,2), (1,2,0). Remaining vertex (0,1,2) needs x=0 and z=2. The complement formula replays all named lanes. The prospective prediction is five winners at k=1 for every price.

Nonfacet clauses can defeat the prefix. Take the integral square 0<=x,y<=1 with redundant coordinates u=x+y, v=2-x-y, w=x-y+1, t=y-x+1 all bounded in [0,2]. Their zero endpoints single out the four corners. Four vertices can win at k=1 although the facet-only prefix is three. This box slice is outside shipment scope.

The archived three-district quota example has t2=t1 and t3=1-2t1 on 0<=t1<=1/2. Endpoints are native (0,0,1) and fractional (1/2,1/2,0). The rational face and orientation counts persist, but minimizing t3 gives rational minimum zero with no native replay. Requiring t3=0 makes the gap a feasibility failure. Arbitrary rankings of nonextreme integer plans also defeat the uniform bound: the integer segment [0,2] in order 1,0,2 has three productive rows at k=1 versus h-prefix two.

## 5. Matched controls and falsifiers

Use ordinary polytopal line shelling and generic linear orientations as structural controls. Independent exact bound fixing derives vertices and facets. Use exact min-cost flow with fixed lane bounds and lexicographic ties as strong original optimizer. Small full integer-box enumeration with literal endpoint replay is the sealed original oracle. Coverage-union search over native acceptance masks independently computes arbitrary-order capacity under finite guards. The new original certification measure is the minimum budget selecting each named plan, with exact scenario winner counts and arbitrary weighted list compression. Strong matched controls give equal answers where applicable. No headroom over them is established. Measure original retained row count against the uncompressed list solely as a mathematical count. The five-arm tie stays closed. No speed, learning, financial or priority claim.

Falsify by any discrepancy in literal winners, minimum requirement budgets, sharp h-prefix, arbitrary weighted retention or named witness replay. Include ties, parallel lanes, duplicate clauses, zero capacities, unreachable endpoints, dimension zero, simple higher dimensions, and nonsimple or nonfacet guard checks. Original shipment cases are prospective. Archive and outside-guard examples are development checks.

## 6. Executable and freeze

After matching admission, implement bounded-work JSON input with supply, demand, lanes [supplier,customer,capacity], k, optional costs, and optional weighted extreme plans with IDs and complete lane vectors. Output native status, face and h counts, capacity, per-scenario winners, minimum exposure by vertex with named clauses, and retained original IDs with winner replay. Freeze source, proof, schema, development and finite encoding and enumeration limits by SHA-256 before independent cases are opened.
