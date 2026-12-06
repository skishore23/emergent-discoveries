# Exact ordered capacity after sparse erasures

Every valid instance has capacity 7 or 8. Capacity 8 has a characterization by six surviving cells and three equality tests. The solver uses this characterization for a complete deterministic quartic fallback. It also recognizes every same-order abelian completion up to independent row, column and symbol relabeling, in deterministic quadratic work. On that subclass the capacity is exactly 7, and the verifier checks both bounds in quadratic work.

## Ordered witnesses and the upper bound of eight

Let a *line* fix one coordinate. Two lines of different types meet in at most one native record. On a single line the other two coordinates are injective, even after erasure.

A list of query/witness pairs is valid exactly when each query accepts its own witness and rejects every later witness. Choosing one first-accepted record for each productive query proves one direction. The pair conditions prove the other direction, and any subsequence still satisfies them.

Over the rationals form the matrix whose query/record entry is the product of their three coordinate differences. On an ordered certificate this is triangular with nonzero diagonal, so its rank equals the length. Its rows are linear combinations of the evaluations at the records of the eight squarefree monomials in three variables. This proves the bound of eight, including when queries use the fresh label. This is the direct rank proof from the supplied ordinary references.

## Seven survive every allowed mask

Write h for the number of erasures. Count a hole on each of its three lines, and give each active cell the sum of those three line counts. Each axis contributes at most nh to the sum of weights. The average weight is at most 3nh/(n²−h) ≤ 3n/(n−1) < 4. Thus there is an active pivot (r,c,p) of weight at most 3. Each of its lines has at least n−3 active cells.

For a symbol a distinct from p, let (i,c,a) and (r,j,a) be its cells on the two pivot arms, and let (i,k,p) be the cell of symbol p in row i. Each of the three families of cells is injectively indexed by a. The holes on the three pivot lines together rule out at most three choices. There are n−1 choices, so some a has all three cells active. Choose a surviving (b,c) with b outside {r,i} and a surviving (r,d) with d outside {c,j}. Write ⋆ for the fresh label n.

| Query in order | Witness cell |
| --- | --- |
| (r,c,p) | Any active cell outside the three pivot lines |
| (r,c,⋆) | (i,k) |
| (r,j,a) | (b,c) |
| (r,⋆,p) | (i,c) |
| (i,c,a) | (r,d) |
| (⋆,c,p) | (r,j) |
| (i,j,⋆) | (r,c) |

At most 3n cells are on the three pivot lines, and at most n more are erased, so the first witness exists. The second query rejects the remaining witnesses by the pivot row or column. The third rejects them by symbol a or row r. The fourth uses row r. The fifth uses symbol a and column c, and the sixth uses column c. Each query avoids its own witness by the stated choices and Latin uniqueness. This adapts the supplied group construction using only the surviving Latin incidences. Finding the pivot and first witness takes at most quadratic work. The other choices take linear work with the inverse incidence arrays.

## Exact criterion for eight

Suppose eight queries have ordered witnesses. A query accepting a witness on a line avoids the line's fixed value. It can then reject at most two other records on that line, one for each varying coordinate. Consequently any ordered certificate restricted to witnesses on one line has length at most three.

Two lines of different types support at most five winners. If the first witness is on both, its query rejects at most two on each line, giving at most five total. Otherwise call the first witness's line A and the other line B. Assign the intersection, if any, to B. Six winners would require three A-exclusive witnesses and three B witnesses, by the one-line bound on each subsequence. The first query would have to reject three B witnesses, so it must use B's fixed value. It also avoids A's fixed value. It can therefore reject at most one A-exclusive witness, using the third axis. Six is impossible.

Consider the first two queries q and q′ of an eight-certificate. They are distinct since both are productive. If they agree in two coordinates, the common rejection set lies on the two shared lines. If they agree in one coordinate, the common rejection set lies on that line together with at most two additional points from the crossed choices of the remaining axes. These cases give at most five tail winners by the line bounds and subsequence property. Treat a shared fresh coordinate as an empty line. Thus the first two queries differ on all axes.

Their common rejection set now lies in the six pairwise intersections of a line of q with a line of q′ on a different axis. The six remaining witnesses require six distinct active intersections, so all six exist, neither query uses a fresh coordinate, and each intersection matches exactly one line of each query.

Index these intersections by p_ab for distinct axes a,b, with p_ab matching q on a and q′ on b. For a given axis, the only equality besides the two pairs matching q and q′ is a possible equality of the free coordinate of p_ab and p_ba, where a and b are the other two axes. There are three such optional equalities.

Exactly two optional equalities are necessary. To see this, relabel axes so the first tail witness is p_01. The first tail query must avoid that point and reject all other five. On axis 0 it can choose the q′ pair {p_10,p_20}, the free class or classes among {p_12,p_21}, or an empty class. On axis 1 it can choose the q pair {p_10,p_12}, the free class or classes among {p_02,p_20}, or an empty class. On axis 2 there are four possibilities.

- Choosing the q pair {p_20,p_21} leaves p_02 to axis 1, after which axis 0 cannot cover both p_10 and p_12.
- Choosing the q′ pair {p_02,p_12} leaves p_21 to axis 0, after which axis 1 cannot cover both p_10 and p_20.
- Choosing an empty class covers at most four points in total.
- Choosing the free label of p_10 is allowed only if it differs from the free label of p_01. Covering the four remaining points then requires axis 0 to cover {p_12,p_21} and axis 1 to cover {p_02,p_20}. Both corresponding optional equalities must hold.

For sufficiency, permute axes so that the unequal free labels are symbols. Write q=(r,c,s) and q′=(u,v,t). The intersections and their symbols are as follows.

| Point | Record |
| --- | --- |
| p_01 | (r,v,z) |
| p_02 | (r,j,t) |
| p_10 | (u,c,w) |
| p_12 | (i,c,t) |
| p_20 | (u,j,s) |
| p_21 | (i,v,s) |

Here z≠w, both avoid s and t, the three rows r,u,i are distinct, and the three columns c,v,j are distinct. Use the following order after the first two queries.

| Query | Witness |
| --- | --- |
| (i,j,z) | p_10 |
| (r,v,s) | p_12 |
| (r,v,t) | p_20 |
| (r,c,t) | p_21 |
| (u,c,t) | p_01 |
| (u,c,s) | p_02 |

The equalities in the intersection table give each pair condition. For the first query use any active cell outside its three lines. For the second use a cell on the first query's lines but outside those of the second. The first union has at least 3n−3−h ≥ 2n−3 > 6 active cells by the pairwise intersection bound. Exactly six belong to both unions, so the second witness exists. This proves the criterion with original witnesses, including the lift from the six-cell state to the full active table.

### Searching the criterion

For each of the three choices of unequal axis, orient the other two as rows and columns. For each unordered pair {s,t}, use the ordered convention s<t. Swapping q and q′ preserves the six intersections and their signature, and the existence argument supplies new first and second witnesses in either order. Scan columns j for the two active entries (r,j,t),(u,j,s) and rows i for the two active entries (i,c,t),(i,v,s). For each combination check (r,v,z),(u,c,w) for survival and for distinct symbols outside {s,t}. These checks ensure all rows and columns in the table above are distinct by Latin uniqueness. They are necessary and sufficient for the displayed pattern. Inverse row–symbol and column–symbol lookups take quadratic preprocessing and give constant work per combination. The loops take O(n⁴) operations and O(n²) space in the worst case. The solver lifts its oriented labels back by an inverse axis permutation, preserving all equalities, types and original erasures.

## Quadratic subclass via abelian completion

An abelian completion here is any Latin square on the same axes agreeing with every active cell and isotopic to an abelian group. Its missing cells may differ from the input's erased values.

In additive group coordinates, the two equalities on the free row and column give r+j=t, u+j=s, i+c=t, i+v=s. Hence r−u=c−v, equivalently r+v=u+c, which forces equality on the remaining axis. Even the reorderings that choose a different unequal axis satisfy this argument. Indeed in every axis ordering the abelian equation can be put in the form x+y=z by negating coordinates as needed. The criterion rules out eight for all surviving records of such a completion.

For recognition, pick a row r0 and column c0 each with at most one hole. Such lines always exist. Their values are forced in every same-order completion because a single missing label in a Latin line is unique. Normalize a row r to its symbol in column c0, and a column c to its symbol in row r0. In any abelian isotope this normalization gives the group law with identity T[r0][c0]. For example, if the isotope is f(r)+g(c)=h(s), the normalized labels transported by h and shifted by h(T[r0][c0]) satisfy the additive group law. A row with at most one hole now supplies its full translation permutation on the symbol alphabet.

Process forced row labels, adding a generator only when its label lies outside the current orbit of the identity. In any matching group that translation is the unique group element taking the identity to its label. Check commutation with the earlier generators. Enlarge the orbit by applying the new permutation repeatedly to the old orbit. Commutation maps each old orbit onto another orbit under the old subgroup, and the cosets visited are disjoint until the first return. Each enlargement at least doubles the orbit. Track a predecessor and the applied generator for each new label. Once the orbit is full, the abelian permutation group acts regularly. A permutation fixing the identity commutes with an element sending the identity to any given label, so it fixes every label and is the identity. Therefore the predecessor paths recover every unique translation, and checking all active cells against them is a sufficient test for a completion.

For completeness of recognition, at least n−⌊h/2⌋ rows have at most one hole. A matching group's processed orbit contains all those labels; if it is proper, its size is at most n/2. Thus the only remaining case has even n, h=n, exactly n/2 forced rows, and exactly two erasures in every other row. Any one row outside the orbit has exactly two possible completions, the stated original order of its erased symbols and their swap. In a matching group its correct translation enlarges the orbit to the entire alphabet. The solver tries both and checks their action on every active cell.

There are at most ⌊log₂ n⌋ successful generators. Pairwise permutation commutation takes O(n log² n) operations, which is O(n²). The orbit construction visits O(n) new labels per trial. Constructing the n translation arrays and matching active cells takes O(n²) operations and space. This gives a masked theorem and algorithm even for inputs with no entirely unerased row or column.

## Verification and costs

The checker validates the Latin table and hole mask afresh, then checks original-coordinate witness membership and all pair conditions. It rejects unknown certificate kinds and malformed certificate data.

- `squarefree_rank` is accepted only with eight checked witnesses and null data. The rank argument supplies the upper bound.
- `abelian_completion` carries a pivot and original generator row IDs, with a Boolean swap flag per row. A swap reconstructs the other permutation by exchanging the two erased positions. The checker independently checks commutation, uses breadth-first search for transitivity and reconstructs translations to compare every surviving cell. The witnessed commuting transitive action suffices to define an abelian group law. The checker does not rely on the solver's choice of pivot, orbit order or generator search.
- `cross_exhaustion` is accepted only with seven checked witnesses, null data and no six-cell pattern. The checker builds its own three oriented grids with erasures absent, indexes active cells by symbol and a line coordinate, and exhausts the criterion independently of the solver's original-table lookups.

The stated work bounds count word operations on labels of O(log n) bits, include validation, preprocessing, mask handling, construction, lifting and checking, and use O(n²) words of memory. Reading the explicit input also requires work proportional to its encoding length. The solver and checker each have O(n⁴) general worst-case work. Neither uses a probabilistic upper certificate. The quadratic guarantee is for instances with a matching abelian completion. A general quadratic search for the six-cell pattern remains open here.
