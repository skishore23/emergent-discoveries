# Contract 01 · Minimum withdrawals for seven-winner reserve policies

## 1. Original decision

A catalogue consists of named reserve routes, each with one ingress, one egress and one risk class. No two routes agree in two coordinates, as in a simple properly edge-coloured bipartite graph. Each scenario forbids one label of each type or a fresh label, and accepts a route exactly when it avoids all three forbidden labels. A menu is productive at a scenario if some route is first accepted there. Given k, can we withdraw at most k catalogue records before the menu is chosen so that every menu has at most seven productive scenarios? All records are individually withdrawable and cost one. The optimization version minimizes the withdrawal count. The native output is the withdrawn record IDs. An eight-query menu and its eight actual first-accepted route IDs refute a candidate withdrawal.

## 2. Prediction and proof route

The decision is NP-complete. On catalogues encoded from simple graphs the minimum number of withdrawals equals the original minimum vertex cover, with witnesses mapped in both directions. Arbitrary catalogue withdrawals have a polynomial verifier.

The frozen three-coordinate product rank bound and six-cell necessity use only the no-repeated-pair incidence assumption. Orient the axis with the unequal pair as symbol. The core is

    A=(r,v,z), B=(r,j,t), C=(u,c,w),
    D=(i,c,t), E=(u,j,s), F=(i,v,s).

The three rows, three columns and four symbols are distinct within their groups. For q=(r,c,s) and q'=(u,v,t), let P be the routes avoiding q and Q the routes hit by q and avoiding q'. The frozen six tail queries lift to eight precisely if P and Q are both nonempty for that ordered core. Necessity uses the first two witnesses and sufficiency inserts any member of each pool before the six tail witnesses. Include both orders of the initial queries and all unequal axes. The three parts (core, P, Q) are disjoint. Neutralizing an oriented obstruction requires withdrawing a core member, all of P, or all of Q. Ordinary pair indexing yields polynomial enumeration and checking. Six records alone can exhibit the core and have capacity at most six. This rules out the direct extension that would check only the core.

For every vertex a of a simple graph make an interface (R_a,C_a,Z_a). For each edge e={a,b} choose an order (a,b), take A and C to be its interfaces and add four internal records

    B=(R_a,J_e,T_e), D=(I_e,C_b,T_e),
    E=(R_b,J_e,S_e), F=(I_e,C_a,S_e).

Different letters and subscripts denote distinct labels within each type. Put n+1 guard records on every R_a with private columns and symbols, where n is the graph order. Add n+1 isolated records with three private labels each. This is a valid pair-linear catalogue. Every core record shares at least two coordinates separately with other core records, so guards and isolated records are excluded. Within any budget n a guard on R_a witnesses q' after matching q, and an isolated record witnesses q.

If the unequal axis is symbol, the two matched symbol pairs must be T and S pairs. The two pairs must share a row and a column. For different edges these must be interface labels and would force equal unordered graph endpoints, which simplicity excludes. For a single edge the intersections force A and C. If the unequal axis is row, the column-symbol incidence of the core is a six-cycle, with three symbols of multiplicity two. Eligible records are the four internals per edge. Their column-symbol incidence is a four-edge path from C_a to C_b with private intermediate nodes. Any cycle traverses whole paths and its length is divisible by four. If the unequal axis is column, the row-symbol incidence gives the same obstruction using four-edge paths from R_a to R_b. These exclusions persist after deletions. Thus the live cores are exactly the edges whose designated six records survive, and each lifts under any budget up to n.

A cover withdraws its interfaces. Conversely, take every withdrawn interface vertex and an endpoint for each withdrawn internal route, discarding repetitions and ignoring guards and isolated records. This covers all edges after any successful withdrawal of size at most n. All interfaces give a cover of size n, so this proves equality of optima and both witness maps. The verification test establishes membership in NP. No integrality or cyclic-Latin assumption is needed.

## 3. Strong controls and research decision

The frozen explicit Latin solvers use full incidence indexing, complete native checks, quartic six-cell search and quadratic verified abelian completion on the appropriate subclass. They test one mask and can be called inside an ordinary withdrawal search on Latin-guarded inputs. The unmasked quadratic nonabelian witness also solves a fixed, complete table. Choosing the withdrawal on the new sparse catalogues is the limitation exposed here. The three frozen five-arm ties remain 16/16 each.

An independent general control exhausts withdrawals by size and computes ordered menu capacity by recurrence on remaining witness sets, choosing a query that accepts a remaining route and recursing on its rejection set. A strong ordinary exact optimizer uses native witness-generated clauses in exact SAT/SMT, or generates the identical factored constraints in advance. On encoded catalogues an equally informed ordinary researcher can solve vertex cover directly and lift interfaces. There is no measured headroom over these controls. The concrete bottleneck is exponential withdrawal search and lower-bound certification in general, despite polynomial checking of a proposed mask. The factorization avoids expanding the Cartesian product of the two prefix pools for each core. This is an exact exploratory complexity and witness-transfer nomination.

The rank archive explains the fixed-mask ceiling, but retaining winners for one ranking cannot in general preserve arbitrary future withdrawal scenarios. Shipment shelling and circulation integrality do not supply the inverse optimization here. The transfer is the optimum-preserving reduction and native witnesses between graph vertex cover and reserve deletion. External priority, practical speed, causal archive benefit and wider milestone unification remain open.

## 4. Falsification and review gate

Falsifiers include an eight-menu with no lifted core, a lifted core failing native replay, a spurious core in a graph catalogue, different minima under independent vertex cover, or an invalid emitted route witness or lower proof. Development and independent review should cover isolated records, local patterns with missing prefix witnesses, the alternate axes, single edges, triangles, paths, cycles, disjoint edges and random small graphs. Compare tiny arbitrary catalogues to direct exhaustive menu replay and graph inputs to original subset vertex cover. Include malformed inputs and proof mutations. After matching admission propose bounded JSON CLI modes find-eight, optimize/verify and graph-to-catalogue. Exact optimization certificates include a refutation at budget optimum minus one, branching on every record in an actual eight-menu. Freeze source, proof, schema, development and limits before independent held-out review.
