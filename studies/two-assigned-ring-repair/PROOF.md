# Exact two-ring repair with protected successor slots

## Original decision and witness

A station is an integer ID from 0 to n−1. The original successor permutation is σ. Each station has a fixed ring name A or B, both names are present, and each outgoing slot has an editable bit. An operation exchanges the current successors of two distinct editable slots. A target permutation τ has exactly one cycle of each named ring. A witness gives the original station IDs in each swap and the final successor array. The two objectives are the number of sequential swaps and the Hamming distance from σ to τ.

Let t count mixed cycles of σ, let m count monochromatic cycles of σ, and let 2r count the boundary slots x with different ring names at x and σ(x). Each mixed cycle has equal counts of the two transition directions.

**Theorem.** If t>0, a repair exists exactly when all boundaries are editable and each monochromatic cycle has an editable slot. One schedule achieves the two minima simultaneously:
`swaps = m+r+((r−t) mod 2)` and `changed slots = 2r+m`.
If t=0, for each ring with k>1 original cycles, each of those cycles must have an editable slot. Such a ring contributes k−1 swaps and k changed slots; an already correct ring contributes neither. In both cases an optimal schedule touches exactly the final changed slots. Construction, original replay and checking the lower-bound statistics take linear work and space in the station count in the word model.

## Lower bounds and feasibility necessity

A protected boundary would retain a wrong-ring successor. A monochromatic cycle that is a proper subset of its target ring must have some outgoing slot change, since keeping all its slots would retain it as a separate cycle. In the mixed case every monochromatic cycle is a proper subset of its ring. This proves the pin obstructions and the changed-slot lower bound.

Compose maps right to left. Swapping successors at a,b replaces the current permutation ρ by ρ(a b). Hence any schedule to τ factors δ=σ⁻¹τ into transpositions. For a permutation of n slots the minimum number of transpositions is n minus its cycle count, including singleton cycles. Each transposition changes the count by one, giving a lower bound, and a cycle (a₁ a₂ … aₗ) factors as the left-to-right product of adjacent transpositions (a₁ a₂)(a₂ a₃)…(aₗ₋₁ aₗ). When δ fixes all protected slots this factorization uses only moved editable slots.

On an edge x→y of δ, τ(x)=σ(y) has the ring name of x. Thus x and y have different ring names exactly when y is a boundary. Each cycle of δ has an even number b of boundaries. Its length ℓ contributes ℓ−1 to transposition distance. For b>0 this contribution is at least b/2 plus ℓ−b, since b≥2. For b=0 it contributes ℓ−1.

In the mixed case contract all mixed σ-cycles to one node and each monochromatic σ-cycle to its own node. Project each δ-cycle as a hyperedge on the nodes it meets. The hypergraph is connected. Indeed moving within a σ-cycle or along δ edges can realize a τ step, and each entire τ-cycle contains some mixed station. In particular every monochromatic cycle reaches the mixed node. A projected edge on k nodes can reduce the number of components by at most k−1, so the sum of these values is at least m. A boundary-bearing edge touches the mixed node, and its k−1 is at most ℓ−b. For a boundary-free edge k−1 is at most ℓ−1. This proves the lower bound r+m. The sign of δ is (−1)^(t+m−2), by the original and target cycle counts. The smallest integer at least r+m with this parity is r+m+((r−t) mod 2).

If there are no mixed cycles, δ preserves each ring. On a ring with k original cycles, the original and target cycle counts give a distance lower bound k−1, since each transposition in a factorization supported on the ring changes its cycle count by one. Transposition distance adds across the two ring restrictions. Schedules temporarily crossing the two rings are subject to the same total lower bound by the distance formula.

## Mixed construction on original slots

A maximal same-ring run is a path from its first station to its boundary tail, inclusive. Its internal successor slots stay fixed. Index the pairs so that A run i precedes B run i in σ and B run i precedes A run S(i). This permutation S on r indices has t cycles. Let X,Y be full cycles on r indices. On the compressed mixed runs the endpoint sends A_i to A_X(i) and B_i to B_Y(i), always attaching to the next run's first station. On boundary slots, δ sends A_i to B_{S⁻¹(X(i))} and B_i to A_{Y(i)}. Every relative cycle alternates A and B. Its two-step restriction on A is Y S⁻¹ X, and the latter has one cycle for each cycle of δ on the boundary slots.

Let D be the identity if S is even and the swap of indices 0 and 1 if S is odd. Odd S requires r≥2. The product S D is even. Factor S D=U V into full r-cycles and set X=U and Y=D V D⁻¹. Then X D⁻¹ Y=S and Y S⁻¹ X=D. With r=1 this is the identity on one index, with one relative cycle of length two on the original boundaries. Generally D has r−epsilon cycles, so factoring the alternating relative permutation takes 2r−(r−epsilon)=r+epsilon swaps. Use adjacent transpositions on the actual station IDs of each relative cycle. This reattaches all runs, producing two cycles on the mixed stations, and every boundary changes.

For each monochromatic original cycle use one editable slot and swap its current successor with that of a fixed boundary in its own ring. This merges the two cycles and costs one swap. The new slot now points outside its original cycle, and the boundary continues to point within its own ring, so both remain changed. For t=0, a ring starting with k>1 cycles uses a fixed editable slot in its first cycle and a fresh editable slot from each of the k−1 others. The final fixed slot points into the last appended original cycle and the other slots point outside their respective cycles. A ring already correct uses no slots. These constructions give all claimed minima and never touch a protected or finally unchanged slot.

## Constructive full-cycle factors

The existence result is classical. [Bertram](https://doi.org/10.1016/0097-3165(72)90102-1) · [Cejtin and Rivin](https://arxiv.org/abs/math/0303036)

For an odd-length cycle C of length l, use C^((l+1)/2) for each factor. Its square is C and the exponent is relatively prime to l. Pair all even-length cycles, which occur in even number. On the first two labels of a pair, the product (a b)(c d) is the square of (a c b d). To append two new labels u,v after a current label a in a cycle of the desired product P=L R, extend both current factors by fixed points. Set b=R(a), T=(b v u), L'=L T and R'=T R. Then
`L' R' = L T² R = L R (a u v) = P (a u v)`.
Each factor inserts the two fresh labels into its single cycle. Appending consecutive pairs in the two desired cycles gives the needed product on that block. Finally to join two disjoint blocks with representative labels a,b and combined factors L,R, take L(a b) and (a b)R. Their product is unchanged and both factors merge their two cycles. Repeat until all blocks are joined.

Successor arrays perform each insertion in constant work. The block join uses a predecessor array of R to update its two affected sources and update the two inverse entries. Each label is visited a constant number of times across cycle decomposition, splicing, run indexing, relative factorization, replay and output. Arrays, input, endpoint and swaps occupy O(n) words. Counts fit O(log(n+2)) bits. JSON formatting and parsing have their explicit byte costs. No empirical relative performance claim is made.

## Archive boundary and native example

The sequential calibration archive attains p+q−2 swaps for a connected component when freely arranging its lengths. Here the fixed union of the original and final cycles is transitive when t>0, so that bound is t+m. The exact obstruction is the number and parity of boundary pairs, with excess r+((r−t) mod 2)−t. Same-ring outslot edits may never be needed on mixed runs, even if the archived unrestricted merge and split path might use them. The orientable-map archive distinguishes integral feasibility from changed-slot optimality. For this successor family, mandatory boundaries plus one editable attachment per monochromatic component yield an exact changed-slot lower bound and the same witness attains both optima.

For σ=(0 1 2 3 4 5 6 7), an editable AAAABBBB assignment is repaired by swapping slots 3 and 7. With ABABABAB, the swaps (0,1),(1,2),(2,5),(4,7),(6,3) give final successors [2,3,6,7,0,1,4,5]. The corresponding minima are (1,2) and (5,8). Fixing one alternating slot makes the alternating instance infeasible. These examples use identical original cycle lengths and prescribed ring sizes. The four-station alternating example already disproves using the component bound alone, since four required changes and the necessary odd parity force three swaps.

## Running and checking

Run `python3.13 -B two_ring.py` and supply one JSON object with arrays `successor`, `ring` (integers 0 and 1) and `editable` (booleans). The output is one JSON object. For a feasible input it returns `status=optimal`, both counts, the named swaps, the changed slots and the final array. Infeasibility returns an obstruction and an original slot or cycle representative. Malformed input returns `status=invalid` with exit status 2.

Run `python3.13 -B audit_two_ring.py` for literal legal-swap BFS and direct successor enumeration. The latter fixes protected successors and enumerates all assignments of the other successor values. The former explores the original successor states and tests their target cycles directly. It computes shortest path distance and minimum Hamming distance independently, even when they could occur at different target states. The audit verifies the solver witnesses attain both. All partitions of n≤7 into original cycle lengths suffice under relabeling, with all pin assignments and all ring assignments up to exchanging the two names. Seeded larger cases exercise explicit labels and both ring names. The larger reconstruction checks use theorem counts, and are separately reported from oracle tests. [Development results](development-01.json)
