# Methods50 research checkpoint

**Result.** The directed-triangle conclusion holds for every n≤23 by the paper reductions and exact finite neighborhood checks below. More generally, the proof gives a necessary two-neighborhood inequality at any root of an out- and in-regular triangle-free graph, plus an inequality for a saturated neighborhood in the irregular case. This is a scoped derivation, with no novelty claim. The full conjecture remains open in this work.

## Degree census and the regular two-neighborhood inequality

Delete excess outgoing arcs independently until every vertex has outdegree d=ceil(n/3). Orientation and triangle-freeness survive. At a root v let A be its out-neighbors, B its in-neighbors of size b, and C its non-neighbors. No arc goes from A to B, and no arc goes from A to v. Consequently
```
delta_out(G[A]) >= d - |C| = b + 2d - n + 1.                (1)
```
Some root has b≥d. If smaller orders are known, the induced graph on the d vertices of A has a vertex of internal outdegree at most floor((d−1)/3). This imposes b≤n−1−2d+floor((d−1)/3) at every root. More generally, if k=b+2d−n+1>0 and the graph is a smallest-order counterexample, every sink strongly connected component of G[A] has at least 3k+1 vertices: its vertices retain all their local outgoing arcs, and the smaller-order conjecture applies to it.

Suppose now that both degrees are d. Put m=n−1−2d. Set alpha(a)=outdegree in A for a∈A, beta(y)=indegree in B for y∈B, and let T_A and T_B be their sums. For U,V disjoint put e(U,V)=number of arcs U→V. There are exactly d²−T_A arcs A→C and d²−T_B arcs C→B. For any arc y→a with y∈B and a∈A, the set of C targets of a and the set of C predecessors of y are disjoint, or else form a directed triangle. Hence
```
alpha(a) + beta(y) >= 2d-m.                                (2)
```
The total indegree in C bounds e(B,C) by dm−(d²−T_A), and total outdegree in C bounds e(C,A) by dm−(d²−T_B). Accounting for the d arcs B→v in B's outgoing census, and for the d arcs v→A in A's incoming census, gives
```
max(2d²−d−dm−T_A−T_B, 0) <= e(B,A)
  <= number of pairs (a,y) with alpha(a)+beta(y) >= 2d-m.
```
There is also a stronger bound with the separate totals. The incoming census of C gives e(B,C) ≤ dm−d²+T_A, whereas its outgoing census gives e(C,A) ≤ dm−d²+T_B. These alone yield the mixed total above. To get separate bounds, use in/out balance on B and on A: e(B,C)−e(C,B)=−d−e(B,A), and e(A,C)−e(C,A)=d+e(B,A). Those equalities yield the same mixed lower bound when combined with the C capacity. Therefore the valid lower bound used for the final certificate is the mixed one. The stronger max-of-two expression in the initial scripts needs replacement before those outputs can justify any orders in which the mixed comparison differs.

## Finite comparison

In the regular cases alpha and beta are outdegree profiles of triangle-free orientations on d vertices, reversing B for beta. Each minimum is at least d−m. For positive minimum, a shortest directed cycle is chordless and has length at least four. Thus there are at least two missing pairs, so the profile sum is at most d(d−1)/2−2. At least four entries are at most d−3, since a cycle vertex can send only to its successor and to vertices outside the cycle. The corrected relaxed checker enumerates all sorted integer profiles satisfying these conditions. The maximum of the eligible pair count minus the mixed lower bound is −8, −6, −3, −13 and −4 for orders 12,15,18,20,23 respectively. Since the enumeration is over a superset, each negative maximum excludes all realizable profiles.

For order 21 the relaxation fails with maximum slack +7. The exact profile check instead pins a shortest cycle on the first c labels for each c=4 through 7. It recursively tries no arc and both orientations for each remaining pair, pruning an added x→y precisely if y→z→x already exists. This enumerates all realizable profiles up to relabeling. There are 85 positive-minimum profiles, the largest mixed-count slack is −2, and the only profile of minimum at least two is seven copies of two.

## Induction through 23

For d≤3, a vertex with b≥d gives an out-neighborhood of positive minimum by (1). It has at most three vertices, so it cannot contain the directed cycle a positive minimum entails. For d=4,5,6, the already settled orders through nine bound every internal minimum on A by one. Hence b≤n−2d everywhere, and since average b=d and n≤3d this forces n=3d and every b=d. The relaxed checks exclude those regular cases.

For d=7 the already settled order seven bounds b by n−13. Order 19 is impossible by the indegree average. Order 20 is regular and the relaxed check applies. At order 21 the maximum indegree is at most eight. If every indegree equals seven the exact profile check applies. Otherwise choose b=8. Then |C|=5 and the internal minimum on the seven vertices of A is at least two. By the exact profile check it is two everywhere. Each vertex of A sends to all five members of C. Each C vertex already has seven incoming arcs from A, so e(B,C)+e(C,C)≤5, where e(C,C) counts internal arcs. All 35 outgoing arcs from C go to B or stay in C, so e(C,B)≥30.

Let B_0 be the vertices of B with no arcs to A, and put g=|B_0|. If C→y and y→a for y∈B and a∈A, then a sends back to that C vertex. Thus every C→B arc goes to B_0 and g≥6. The 7g outgoing arcs of B_0 can send at most g to v, g(g−1)/2 inside B_0, g(8−g) to the rest of B, and five to C. This would require 6g≤g(g−1)/2+g(8−g)+5. The right minus the left is (3g−g²)/2+5, negative for 6≤g≤8. This excludes the irregular branch.

Finally for d=8 use the already settled order eight to bound the local minimum by two. At order 22 this gives b≤7 everywhere, contradicting the average eight. At order 23 it gives b≤8, forcing regularity, and the relaxed check excludes it.

## Scope and failures

At order 24 the same census allows maximum indegree nine. The irregular branch forces a local minimum of two on eight vertices but no longer gives the seven-vertex saturation. Even for the regular branch the inequality can pass on genuinely realizable local profiles. A four-cycle dominated by a transitive prefix of four vertices has profile (1,1,1,1,4,5,6,7). Its reverse realizes the corresponding indegree profile. These two profiles have 15 eligible pairs against a required 12. They do not constitute an ambient graph or a counterexample. The remaining question is simultaneous compatibility of the two incidence matrices through C, their shared capacity constraints, and triangle exclusions at other roots.

The final finite certificates are methods50-relaxed-mixed.py and methods50-local-profiles-mixed.py with their logs. The initial scripts used an unjustified separate-total lower bound. They are retained as failed routes; all exclusions above use the corrected mixed bound. No whole-graph census was run. The first Lean file remains immutable and retains its field-resolution error. The separately hashed v2 fixes that error and strictly elaborates the exact conjecture. The bounded-order result is a paper derivation with executable finite checks, with no Lean proof claimed.

The published sufficient density bound of Hladký–Král’–Norin and the restricted-pattern analysis of Razborov keep information discarded by degree profiles. Nathanson's Cayley and transitive results give structured ordinary comparisons. The scoped finite derivation and local obstruction do not strengthen a published general threshold or establish priority.
