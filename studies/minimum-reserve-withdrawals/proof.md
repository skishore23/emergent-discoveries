# Exact reserve-catalogue hardening

## The original relation

A route has a name and three typed coordinates. Pair-linearity means a line fixing one coordinate has injective coordinates on the other two axes, and two lines of different types meet in at most one route. A query accepts when the three coordinate comparisons are all unequal. A null query coordinate denotes a fixed fresh label absent from the catalogue.

A productive menu of length k has k original witnesses, one first accepted at each step. Equivalently, each query accepts its own witness and rejects all later witnesses. This condition is inherited by subsequences. Assign distinct rational numbers to each type's labels and fresh label. The product of three coordinate differences evaluates to a triangular matrix with nonzero diagonal on the paired lists. Its columns lie in a linear span of eight squarefree monomial evaluations, so k is at most eight.

## Exact characterization of eight after arbitrary withdrawals

Any subsequence of witnesses on one line has length at most three. The first query in the subsequence avoids the fixed label and can reject at most two others on that line. Two lines of different types contain at most five witnesses. If the first witness is in their intersection, each line contributes at most two additional witnesses. Otherwise, allocate the possible intersection to the line not containing the first witness. Six witnesses would require three on that line and three exclusive to the first line. The first query must use the other line's fixed value to reject three there. It avoids the fixed value of its own line, so it can reject only one witness exclusive to that line.

Let q and q' be the first two queries of an eight-certificate. They differ because both are productive. If they share two coordinates, the records hit by both lie on the two shared lines, since the distinct residual coordinates are on the same axis. If they share one, the common hits are on the shared line or in at most two crossings on the other axes. Both possibilities cap the tail at five. Fresh coordinates have empty lines and obey these bounds. Thus q and q' differ on every axis. Precisely six distinct native crossings must survive, one p_ab on the line of q on axis a and the line of q' on axis b for each a different from b. Each matches exactly one line from either query, since otherwise the six crossing slots would include a repeat. On each axis, the free coordinates of the two crossings with both other axes fixed avoid the q and q' values. The free pair may agree or differ.

Rename axes so the first of the six tail witnesses is p_01. The third query avoids this point and must cover the other five with its selected labels. On axis 0 its available nonempty classes are the q' pair {p_10,p_20} and free classes among {p_12,p_21}. On axis 1 they are the q pair {p_10,p_12} and free classes among {p_02,p_20}. On axis 2 the q pair {p_20,p_21} leaves p_02 to axis 1 and would require axis 0 to cover both p_10 and p_12, which is impossible. The q' pair {p_02,p_12} similarly leaves p_21 to axis 0 and asks axis 1 to cover both p_10 and p_20. An empty class covers too few points. The only remaining axis-2 option is the free class of p_10, which must exclude p_01. To cover the remaining four points now requires both free pairs on axes 0 and 1 to agree. Exactly one axis has an unequal free pair.

Orient that axis as symbol. The six routes and the tail certificate are

| Record | Coordinates |
| --- | --- |
| A | (r,v,z) |
| B | (r,j,t) |
| C | (u,c,w) |
| D | (i,c,t) |
| E | (u,j,s) |
| F | (i,v,s) |

| Tail query, in order | Witness |
| --- | --- |
| (i,j,z) | C |
| (r,v,s) | D |
| (r,v,t) | E |
| (r,c,t) | F |
| (u,c,t) | A |
| (u,c,s) | B |

The three rows, three columns and four symbols are distinct within their respective types. Direct comparison verifies the tail accepts its own and rejects later witnesses. Both first queries q=(r,c,s), q'=(u,v,t) reject the entire tail. Let P be the routes avoiding q and Q the routes hit by q and avoiding q'. Exactly when both pools are nonempty we can prepend q and q' with native witnesses from P and Q, respectively. Any eight-certificate necessarily has these pools for its ordered first two queries. Thus exhaustion of ordered cores with this prefix check is a complete upper verification. A core without the prefix witnesses can fail even when more than eight routes survive, for example with arbitrarily many additional isolated routes, which all avoid both q and q'. No guard or isolated route as used below can create another core.

## From vertex cover to withdrawals and back

For a simple graph G with n vertices, each vertex a contributes (R_a,C_a,Z_a). For an edge e={a,b}, put its two interfaces in positions A and C and use internals B=(R_a,J_e,T_e), D=(I_e,C_b,T_e), E=(R_b,J_e,S_e) and F=(I_e,C_a,S_e). Distinct names are distinct within their types. Add n+1 guards on each R_a with private columns and symbols, and n+1 isolated routes with three private labels each. All records are individually withdrawable. The construction is pair-linear, since the only repeated pairs that could use vertex interface labels would have to reuse an edge, and all other labels and their repeated uses are those explicitly displayed.

A core route must repeat at least two of its labels separately in the core. Guards and isolated routes are therefore excluded. For an unequal-symbol core, its two repeated symbol pairs at T and S must share a row through D,F and a column through B,E. A pair selected from an edge has one private and one interface label of each of these types, and its interface row and column refer to opposite endpoints. Thus two pairs from different edges would need those same two opposite endpoints, contrary to simplicity. Within an edge, the two pairs force the remaining crossings to be its interfaces. For unequal row, all three symbols of the core occur twice and the column-symbol projection is a six-cycle. The only eligible records are the internals and each gadget contributes a path of four edges between its two interface columns, with all internal nodes private. A cycle uses full four-edge paths, so it cannot have length six. For unequal column, the row-symbol projection is a six-cycle and the paths between interface rows again have length four. Deletions cannot introduce a core. Any intact edge core has the required prefix witnesses within budget n, supplied by an untouched guard on R_a and an untouched isolated route.

A graph cover withdraws its vertex interfaces and kills all cores. Map each withdrawn interface to its vertex and each withdrawn internal route to either endpoint of its edge. Discard duplicates and ignore guards and isolated routes. If the mask succeeded within budget n, every edge had an interface or internal withdrawal, so the projected vertices form a cover of size at most the mask size. Since withdrawing all n interfaces succeeds, the exact minima agree. The reduction is polynomial, with O(n² + |E|) records. The strong fixed-mask test is polynomial and checks a decision witness of size at most the catalogue. This proves NP-completeness and the constructive optimum transfer.

## Executable certificates

The solver joins the two repeated symbol pairs by the middle row and middle column and checks all three rotated axis orders. Both pair orders are inspected. The static pools come from original line incidence, and active restriction uses bit masks. For any fixed mask, either the solver lifts a native eight-menu or the exhaustive test proves no eight-menu exists. The verifier reruns the complete core exhaustion on the claimed surviving catalogue to check a successful withdrawal.

An optimal mask of size b includes a refutation of all withdrawals of size at most b−1, except when b is zero. An over-budget response includes the corresponding refutation at the requested budget. Each DAG node includes a directly checked native eight-menu for its represented active set. A successful extension either removes one of the six tail routes, or deletes every member of P, or deletes every member of Q. This also holds for any native menu accepted by the node checker, because its first two queries and six tail witnesses can remain exactly as submitted while a surviving member of each pool replaces the two prefix witnesses. The verifier computes both pools itself, omits a whole-pool branch only when its deletion cost exceeds the budget, and checks every remaining branch at the smaller budget. At budget zero the checked menu already refutes the state. DAG references decrease and a reused node must describe the same active set and remaining budget. Thus a valid proof covers all withdrawals within its declared budget independently of how the solver selected the obstruction.

The finite search can be exponential in the budget. A direct branch over each member of a native eight-menu proves a bound of eight to the power of the budget times polynomial work. The implemented factored branch also has at most eight choices and each branch deletes at least one route. A successful fixed mask is polynomial to verify. Lower proofs can grow exponentially. The implementation stops with a limit response when the declared bounds are exhausted.

## Scope and controls

The ordinary native oracle enumerates rejection sets, then memoizes maximum productive length over remaining record sets. Exhausting withdrawals and running this oracle gives a complete small-input comparator. Independent graph subset enumeration gives the original optimum on the encoding. An equally informed ordinary exact solver can use native witness-generated hitting clauses or the same factored constraints. The result supplies no demonstrated speed, cost, learning or priority advantage. Retaining weighted representatives from one fixed catalogue does not preserve arbitrary withdrawals. For any omitted route, withdraw all others and the all-fresh query selects precisely that original route. The shipment support-selection and integral-lift results retain their distinct hypotheses. The prior five-arm result stays closed.
