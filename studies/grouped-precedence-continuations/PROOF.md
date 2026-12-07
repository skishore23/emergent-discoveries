# Minimum edits that break a named precedence schedule

A precedence record represents a strict order between two distinct named tasks.
A disclosure orients each comparison. A task list is feasible precisely when
it orders the resulting directed records, including the fixed records. Call
a disclosure bad if the graph admits no such order. The distance of an instance
is the minimum number of controls changed from its baseline in a bad
disclosure, or infinity if none exists.

## Guarded native construction and reduction

Let stages run between consecutive junctions. Each stage has at least one
forward route, and route interiors are private. For an ordinary fixed link
retain the original record. For a conditional forward link from u to v, use
fresh steps a and b, fixed records u→a and b→v, and one named comparison
a→b when the literal is true and b→a otherwise. The return record goes from
the last junction to the first. Each control occurs in either one comparison
or two comparisons with opposite required bit values. The comparator keeps
record identities even when endpoints coincide.

In reverse mode b has no incoming record and a has no outgoing record.
Therefore the reverse record lies on no directed cycle and on no directed path
between junctions. After removing it, the remaining records excluding the
return admit a forward topological ranking inherited from the stage order and
forward gadget expansion. Thus every directed cycle uses the return. Its
remaining records form a first-to-last path via exactly one route per stage.
A fixed route choice can occur on a cycle exactly when it selects no conflicting
literals. For necessity, a graph orientation is evaluated at a single setting.
For sufficiency, assign the selected literals, retain the baseline on the
remaining controls and expand every selected route, appending the original
return. Distinct private interiors and the ordered junctions ensure a simple
cycle. This proves the named witness lift. Any supplied acyclic setting can be
replayed by emitting a complete topological order and independently checking
every named record against its index in that order.

The optimal cost of a consistent route choice is exactly the number of
selected literals differing from the baseline. Each selected control occurs at
most once because its only possible mate requires the opposite value. Any
setting realizing the choice must pay once for every such literal. Assigning
the chosen literals and filling all remaining bits from the baseline attains
that count. Hence budget K succeeds precisely when the distance is at most K,
including equality and distance zero. An empty feasible choice set has infinite
distance.

## Frontier dynamic program

At the cut after a stage, store the subset of crossing controls whose first
occurrence was selected. For a fixed prefix this subset determines all future
consistency tests. The first occurrence of a retired pair has no future mate,
and a wholly future pair can have no selected past occurrence. A route
containing both occurrences of a pair is invalid. Pairs with both occurrences
in the same stage, on distinct routes, create no conflict since the stage
takes just one route. For any remaining route, checking against the current
subset rejects exactly those choices whose selected occurrence has a selected
past mate. Remove controls whose second occurrence just went by and keep or
insert selected occurrences that still have a future mate. This proves the
transition by induction. The additive objective allows a minimum-cost prefix
and one backpointer per subset. At the final cut the only possible subset
is empty. Its minimum gives the distance and its backpointers give the original
witness. If the table empties there is no compatible full choice.

Let L be the number of declared links, R the number of routes, l the number
of stages, m the number of controls and w the number of crossing controls
at the widest stage cut. There are at most 2^w states per cut. With indexed
m-bit masks there are O(L + 2^w R) mask operations and O(L + l 2^w)
records including reconstruction information. Bit complexity includes the
cost of operations on m-bit masks and arithmetic on costs up to m.
Original cycle expansion takes linear time in the emitted witness length.

## Complexity and a sharp continuation residual

For a 3-CNF formula, give each literal occurrence its own control. Create
one stage for each variable with two routes for truth values. The route
for a truth value selects the positive polarity of the controls for precisely
the occurrences made false by that truth value. An empty route is replaced
by a fixed link. After the variable stages put one stage per clause and one
route per clause literal. Each such route selects the negative polarity of
the corresponding occurrence control. Each control occurs twice, with
opposite values. In any route choice the clause route can select a literal
exactly when the variable route did not mark it false. There is a compatible
choice iff the formula is satisfiable. The instance is polynomial in the
formula size. The native setting and directed cycle verify failure in
polynomial time. Thus failure, including the budgeted problem with budget
equal to the number of controls, is NP-complete and universality is
coNP-complete. This uses the known forbidden-pair path mechanism. The
reduction here realizes it with reversible native comparisons and named
precedence witnesses.

For each w ≥ 1 put w first-half stages before w second-half stages. Stage i
of the first half offers a fixed bypass and a route requiring control i to
be 1. Its partner in the second half offers a fixed bypass and a route
requiring i to be 0. Every subset S of controls is realized by some named
prefix, and every T by some named suffix. A joint original cycle exists
along these routes iff S and T are disjoint. If S and S′ differ, a suffix
consisting of one control in their symmetric difference gives different
answers. Any exact deterministic summary of these prefixes queried by all
such suffixes therefore has at least 2^w distinct values. In the subset order
the continuation matrix is the w-fold Kronecker product of
[[1,1],[1,0]], whose determinant is -1. Its field-linear rank is 2^w over
every field. Original replays check the cycles when the selected route closure
exists and the precise two contradictory named comparison records otherwise.
The lower bound concerns complete route-prefix behavior and field-linear
factorizations. It leaves open compact symbolic representations of the
transition rule and native scalar optimization on the unsplit graph.

## Ordinary explanations and the archive

The supplied review credits the established forbidden-pair path results,
including disjoint and halving pair restrictions. Reduced ordered BDDs and
the disjointness matrix are standard. The derived result is the exact
transport of a grouped precedence Hamming query and its named witnesses,
with a tight frontier for the specified route-continuation interface.
Mathematical priority for this combination is unresolved. [Forbidden-pair DOI](https://doi.org/10.1016/j.dam.2009.03.018) · [Forbidden-pair paths](https://arxiv.org/abs/1111.3996) · [BDD reference](https://doi.org/10.1109/TC.1986.1676819) · [Disjointness](https://web.cs.ucla.edu/~sherstov/pdf/mfcs-disjointness.pdf)

The plane parity archive shows that a directed elementary circuit can certify
global failure if its local requirements can be lifted to a single native
disclosure. Here consistency requires matching bits across distant stages
and encodes SAT. The continuation-rank archive separates full continuation
information from the cost of retaining winners. Here exact prefix behavior
has exponential rank in frontier width even when an ordinary scalar solver
can avoid representing the whole matrix. The disjoint-lock archive shows
that a collection of individually usable named fragments can fail to fit
together. In this family a shared control provides the conflict even though
all private route steps can be retained. The proof preserves the separate
named-cycle counterexample to universal optimum period two.
