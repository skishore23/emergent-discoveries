# Exact dynamic capacity of ranked reserve menus

Let the outages form a simple graph on IDs 0 through n−1. The plan pool
contains every unordered pair of distinct IDs from 0 through n+1. The
last two IDs are spares. An outage selects the earliest disjoint plan in
an ordered menu. Capacity is the maximum number of selected plans over
all menus. An original certificate names one current outage selecting
each reported plan.

**Theorem.** From an empty graph, a deterministic word-RAM data structure
initializes in O(n+1) time. After each legal insertion or deletion it
returns exact capacity and an original certificate in worst-case
O(log²(n+2)) time. It occupies O(n+(m+1)log²(n+2)) live words for the
current m outages. IDs are fixed, words have Θ(log(n+2)) bits with a
constant number of words per count or address, and the bound includes
reconstruction. I/O encoding, optional full invariant checks, and Python
allocator retention have separate costs.

## Reduction to typed pair selection

The [static theorem](PROOF.md) supplies the following criterion.
A first plan {x,y} is feasible exactly when some outage is disjoint from it.
Set z to its adjacency bit. Its surviving outages are two stars with
arm sizes deg(x)−z and deg(y)−z and with center edge indicator z. For
nonempty input the capacity is one plus the maximum feasible residual
score, saturated at five. The score is five when there are at least five
edges and both arms have at least two edges. Otherwise it is four when
there are at least four edges and both arms have at least one edge.
In all other cases it is the smaller of three and the edge count.
The archived reconstruction samples up to three edges per arm and the
center edge, then solves the sampled instance directly.

Type each vertex, including each spare, by min(degree,6). Replacing
true degrees by types preserves the score. If any degree is truncated,
its truncated arm is at least five even after subtracting z. The
five-edge and four-edge totals are already satisfied by that arm, and
the one- and two-edge arm predicates are preserved individually. The
case with no truncated degree has identical inputs.

Use the archived representative scheme with online selection. Pick an
edge e. For each x in e, choose an edge f avoiding x if one exists. For
each y in f choose an edge avoiding x and y if one exists. A feasible
plan either avoids e, contains an x in e and avoids the corresponding f,
or equals {x,y} for one of the inspected pairs and can use that pair's
representative. Thus at most seven current edges suffice. For each
representative, exclude its two endpoints. Enumerate the constant set of
unordered type pairs and both adjacency bits. A feasible pair in a class
has the common score of its type and adjacency parameters. Ordered pairs
with the smaller type in the row suffice. Selecting any pair from a
maximizing class and its representative gives an optimal first move.

## Index and exact complement counts

Pad the ID range to a power of two and use binary heap positions for
dyadic intervals. Each directed orientation of an outage is one point.
An untyped index stores every point and there is a separate index for
each ordered pair of types. In each index an outer binary tree stores
the occupied row paths, and each outer node roots an inner binary tree
of column multiplicities for its row interval. Point edits update all
the row ancestors and, for each, the column path. A dyadic rectangle
I × J therefore has its directed edge count by two path lookups.
Unary membership trees store positive types. Type zero is the number of
real IDs in the interval including spares, minus the counts of all
positive types. Padded positions contribute zero.

For distinct excluded IDs in S, where |S|≤2, first take the rectangle's
edge count. Subtract the count in each excluded row and each excluded
column lying in the rectangle. Add back their intersections. This gives
the directed edge count E. For a typed complement query let A and B
be the counts of the row and column types in their respective intervals
after the exclusions. The count of admissible missing pairs is
AB − E − D. If types differ, D is zero. If types agree, D is the
population of that type in the intersection of the intervals after the
exclusions. Dyadic intervals are disjoint or nested, so the intersection
is empty or the finer interval. Original outage points lack loops, so
the diagonal and E subtract disjoint parts of the Cartesian product.
Direction is retained throughout the count, including same-type queries.

To select a point with positive count, descend the row interval,
testing the left child and using the right when the left count is zero.
Fix the resulting singleton row and descend the column interval in
the same way. Additivity over disjoint halves maintains positivity and
the final two singletons recover original IDs. The untyped index with
edge counts alone handles the representative scheme. Reconstruction
uses the untyped column trees at the selected rows to enumerate up to
three neighbors other than the opposite center. Each enumeration
visits O(log(n+2)) nodes because it stops after at most four leaves
and traverses only occupied paths and their empty child checks.

## Reclassification, reclamation, and bounds

Only the two edited endpoints can change type. On a transition both
the old and new degrees are at most six. Before an edit, enumerate the
old incident edges of transitioning endpoints. Remove the typed copies
of their union and, on deletion, of the edited edge. The list has
constant size and can be deduplicated by scanning it. Update the
membership trees, the two degrees and the untyped index. Insert typed
copies of the listed surviving edges, plus the inserted edge when
applicable. All old copies were addressed by old types and all new
copies by new types. Every unaffected edge has unchanged types.

A point or unary edit uses only binary path descent and integer counter
arithmetic. An inner subtree whose count reaches zero has no positive
descendants and is released on the return from the update. An outer
node with zero count has empty row descendants and no column tree,
and is released in the same way. The Python code checks these
conditions at the point of detachment. Each record has a single
structural owner and the empty graph retains no index nodes.
The number of live binary-tree nodes charged per point is
O(log²(n+2)), and unary membership trees across positive types have
O(n) nodes since there are six trees of depth equal to the padded ID
universe's depth. During an edit the index contains at most a constant
number of additional points and the recursive stack is logarithmic.
Thus repeated edits do not accumulate structural records.

The word-RAM accounting counts fixed-size record operations and live
records. If packed storage is required, each node has one owning
link and a constant number of outgoing links. Store a backlink to the
owner with each record. Defer recycling until the edit finishes, then
fill each retired slot with the last live record and fix that record's
owner and its children's backlinks. Retired slots can be marked and
skipped from the end, and an empty trailing slot can be dropped.
Each release, move and backlink fix costs constant work. The reference
Python implementation uses object references and its runtime manages
freed allocations. Resident set size is outside the live-word claim.

Write H = ceil(log₂(n+2)). The index changes only a constant number
of points per update, for O(H²) work. Each count uses a constant
number of path pairs, for O(H) work, hence a full selection uses
O(H²) work. In particular this accounting proves the stronger
O(H²) update bound for the specified dyadic index. Generic rectangle
decomposition is unnecessary because the descent queries a dyadic
interval or a singleton in each coordinate. There are only constantly
many representative selections, type tests and final pair selections.
The executable uses the same dyadic paths. All counts are nonnegative
and at most (n+2)² before the constant-term arithmetic.

The archived constant-size subset solver returns a certificate on the
sampled residual. Truncating the arms at three preserves the score
predicates and leaves at most seven edges. Keeping the requisite
prefix of its menu and prepending the chosen first plan preserves
each private witness. Every suffix witness meets the first plan,
every suffix winner precedes any later plan on its own witness, and
the first plan avoids its representative. Other outages do not
affect which plan selects any certified outage. The upper bound
follows from the static criterion on all feasible first plans.
The empty state emits empty lists.

## Evidence and scope

The six-leaf star plus one edge on unused vertices changes six first
pair feasibilities simultaneously and raises capacity from three to
four. The [public worked example](README.md#dynamic-result) gives an explicit legal menu. This example rules out
updating an explicit feasibility entry for each affected pair within
the stated bound. Static recomputation is an exact O(n+m) ordinary
control. Dynamic orthogonal counting and reporting are established
tools. The research claim is the exact maintenance result for this
original update model using bounded reclassification, implicit
complement search, and certificate reconstruction. No empirical
speed ranking, lower bound against dynamic indexing, general
dynamic Grundy result, or external novelty claim is made.

Run `python3.13 -B audit_outages.py` for the independent
original-plan subset control on small cases and the archived static
control on larger cases. The development replay checks 4,261 updates
including a full Gray-code tour after the empty state on five labeled
vertices, seeded small runs, stars with repeated bridge edits, dense
graphs, both endpoints switching type, and return to empty. It
checks the index against original points on audited states and
also compares selected dyadic counts against explicit pair counts.

Run `python3.13 -B dynamic_outages.py --jsonl` for the
streaming interface. The first line is `{"n":9}`. Each subsequent line
is `["insert",0,1]` or `["delete",0,1]` with two distinct original
IDs. Every legal edit produces one JSON object with `capacity`,
`plans` and `witness_outages`. Add `--audit` to check counts, exact
types and index structure after each update. An alternative batch
encoding accepts `{"n":9,"operations":[["insert",0,1]]}` and emits
`{"results":[...]}`. The streaming interface avoids retaining the
operation history and result history. Its optional audit and the
batch wrapper are excluded from the streaming core's resource bound.
