# Capacity of ranked reserve plans under pair outages

## Result

The answer is yes. Given the outage list as word pairs, the algorithm in
`solve.py` computes exact capacity and an attaining menu in deterministic
worst-case $O(n+m)$ time and $O(n+m)$ words on the stated word RAM.
Every instance has capacity at most six, and the six edges of $K_4$
attain six.

An outage and a plan are unordered two-element sets. A plan wins an
outage if it is the first plan in the menu disjoint from that outage.
Each reported witness is an original outage that its plan wins. The
empty graph has capacity zero. For a nonempty graph with edge set $E$,
write $C(p)$ for the edges meeting plan $p=\{x,y\}$, and let $a,b$
count the edges at $x,y$, respectively, other than the possible edge
$xy$. Put $z=[xy\in E]$ and $s=a+b+z$. The exact formula is

```text
capacity = 1 + max score(a, b, z) over p for which E has an edge disjoint from p

score(a, b, z) = 5                 if s >= 5 and a >= 2 and b >= 2
                 4                 otherwise if s >= 4 and a >= 1 and b >= 1
                 min(3, s)         otherwise
```

The disjointness condition always has a feasible plan, namely the two
spares. The formula uses the two arm sizes and center-edge indicator of
each candidate and is independent of how many leaves the arms share.

## Proof

**Ordered witnesses and the bound of six.** Deleting all nonwinning
plans preserves each original winner on its chosen witness. In an
ordered witness certificate, plan $p_i$ is disjoint from outage
$e_i$, and $p_i$ meets $e_j$ for every $j>i$. Conversely, these
conditions make each plan first on its own outage. The plans and
witnesses are automatically distinct. Any subsequence of a certificate
is a certificate on its own set of outages.

Assign each resource $v$ the column $(1,v,v^2,v^3)^T$ over the
rationals. For any certificate of length $k$, form the $k\times k$
matrix with entry (i,j) equal to the determinant of the four columns
indexed by $p_i$ followed by $e_j$, with the two IDs within each pair
in increasing order. If a resource is shared, two columns coincide.
If the IDs are distinct, the determinant is nonzero because a nonzero
polynomial of degree at most three cannot vanish at four distinct points.
The matrix is lower triangular with nonzero diagonal, so its rank is
$k$. Expanding each determinant along its first two columns expresses
every row as a linear combination of the six fixed rows of complementary
two-by-two minors of the outage columns. Hence $k\le 6$. The
determinants are used only in the proof.

**First plan and residual graph.** A winning first plan $p$ removes
every edge outside $C(p)$. Its witness can be any one of those
removed edges. Every witness in a continuation on $C(p)$ meets $p$,
so prepending $p$ and its witness preserves the continuation's
certificate in the original problem. Starting with any optimal
certificate, its tail is a certificate on $C(p)$. The bound of six
allows the capacity of $C(p)$ to be saturated at five when taking the
maximum. The remaining graph is the union of two stars with an optional
edge between their centers.

**Two-star capacity through five.** Any one, two or three distinct edges
admit a certificate using all of them. To protect the first of three
edges, choose an endpoint outside it from each of the other two edges.
If the choices coincide, pad the plan with a spare. Apply the same
argument to a single remaining target, and use both spares at the last
edge. For four edges with a common endpoint, a plan
avoiding its first witness must avoid the common endpoint, so its two
resources can meet at most two of the other three edges. By the
subsequence property, such four edges cannot all be used as witnesses.

Four witnesses require at least four edges and a nonempty arm on each
side, since with either arm empty the graph is a star. Five witnesses
require at least five edges and at least two in each arm. If one arm
has at most one edge, any five witnesses include four edges at the
opposite center. These are the upper bounds for the score.

For the converse, every graph passing the four-edge test contains one
of the three four-edge cases below, obtained by selecting the indicated
number of edges in each arm, up to swapping centers. For $z=0$ choose
(1,3) or (2,2), and for $z=1$ choose (1,2) and the
center edge. A graph passing the five-edge test contains the case
(2,3,0) if $z=0$ or (2,2,1) if $z=1$.
All possible overlaps in these selected edges occur in the table.
The centers are 0 and 1. The left arm uses leaves $2,\ldots,a+1$.
The right arm uses the first $c$ left leaves and $b-c$ new
consecutive leaves starting at $a+2$. Here $c$ counts common leaves.

| $a,b,z$ | $c$ | First plan | Its unique disjoint edge |
|---|---:|---|---|
| (1,3,0) | 0 or 1 | (1,3) | (0,2) |
| (2,2,0) | 0 | (0,4) | (1,5) |
| (2,2,0) | 1 | (0,2) | (1,4) |
| (2,2,0) | 2 | (0,2) | (1,3) |
| (1,2,1) | 0 | (0,3) | (1,4) |
| (1,2,1) | 1 | (0,2) | (1,3) |
| (2,3,0) | 0, 1 or 2 | (1,2) | (0,3) |
| (2,2,1) | 0 | (0,4) | (1,5) |
| (2,2,1) | 1 | (0,2) | (1,4) |
| (2,2,1) | 2 | (0,2) | (1,3) |

In each four-edge case, the other three edges use the preceding
three-edge construction. In each five-edge case, the remaining four
have no common endpoint and are still covered by centers 0 and 1.
A four-edge graph covered by those two centers and lacking a common
endpoint has two nonempty arms. It is therefore one of the four-edge
cases. This proves the lower bounds and completes the formula.

## Linear search and reconstruction

The implementation stores ordinary adjacency lists, including empty
lists for the spares. It searches first plans using at most seven original
outages as possible first witnesses.

1. Retain the first outage $e_0$. For each $x\in e_0$, retain an
   edge $f_x$ avoiding $x$, if one exists. For each $y\in f_x$,
   retain an edge avoiding both $x$ and $y$, if one exists.
   Any plan with a disjoint input edge either avoids $e_0$, or contains
   an endpoint $x\in e_0$. In the latter case it either avoids
   $f_x$, or is $\{x,y\}$ for some $y\in f_x$. The corresponding
   stored edge then exists. Finding these representatives uses at most
   six full scans. They preserve the existence of a disjoint edge for
   **every** plan and supply the actual edge. The remaining input edges
   are still available for computing degrees and reconstructing the tail.
2. For each representative, exclude its two endpoints as choices for
   the first plan. Scan all input edges to handle adjacent center
   pairs, whose arm sizes are their degrees minus one. For nonadjacent
   pairs the arm sizes are the two full degrees, and the score is
   nondecreasing in either. For each allowed center $x$, it suffices
   to find the highest-degree allowed nonneighbor distinct from $x$,
   with degrees capped at five. Such capping preserves the score.
   Bucket all IDs by capped degree once. Mark $x$ and its neighbors
   with timestamp $x$ and scan the bucket order until the first
   unmarked allowed ID. At most $\deg(x)+3$ IDs can be rejected, so
   the total work over $x$ is $O(n+m)$ per representative. The
   search may stop once the score reaches $\min(5,m-1)$.
3. For the chosen pair, keep up to three original edges per arm and
   keep the center edge when present. The score is unchanged under
   this truncation. Each size threshold that could lose edges keeps
   enough of them through its arm minima and the center indicator.
   The sampled graph has at most seven edges. A direct subset dynamic
   program tries legal plans, removes every remaining edge they win,
   and records one of those edges as the witness. For a move that wins
   something, the residual mask is strictly smaller. Every menu is
   represented after dropping moves that win no remaining edge.
   The search uses the sampled endpoints and the two spares. Any other
   resource is interchangeable with a spare for these sampled outages,
   and two spare IDs suffice to preserve distinctness within a plan.
   A plan cannot win twice in the recurrence because its entire
   accepting set is cleared on its first use. The solver uses the first
   `score` moves of the sample's optimal menu and prepends the first
   plan and its retained witness. Outages absent from the sample can
   alter which plan wins *those* outages, while the original witnessed
   wins remain certified.

Building adjacency, degree buckets and markers takes $O(n+m)$ time
and words. There are at most seven representative passes. The
reconstruction scans at most the two chosen adjacency lists and has at
most $2^7$ subset states and 45 plans per state.
It uses only constant auxiliary space beyond the adjacency and input
representation. Each degree, ID, marker and list offset fits in a
constant number of words, since the graph is simple and $m\le n(n-1)/2$.
List construction uses amortized constant time per append,
so its total time is worst-case linear. There is no input-dependent
hash-table search in the core algorithm. JSON decoding and encoding
are the executable's text interface. The word-RAM bound is from the
list of word pairs in the question. Reading JSON additionally depends
on its textual length, including any whitespace.
