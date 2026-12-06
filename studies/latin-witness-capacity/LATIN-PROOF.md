# Exact ordered capacity of Latin squares

In the order-ten affine Steiner loop, the original records (2,3,1) and (0,6,6) have first accepting queries (1,0,6) and (4,7,2). Six more original records each have a different first accepting query in the same menu. The native replay checks all eight. The loop is commutative but has 432 associativity failures. The argument below explains how one such failure leads to an optimal menu. [Worked certificate](latin-example.json)

## Theorem

For a Latin square of order n≥6, the maximum number of productive three-axis inequality queries in one ordered menu equals seven if the square is isotopic to an abelian group table and eight otherwise. An optimum and original private records can be constructed in deterministic O(n²) time and O(n²) words on an indexed word RAM. The three axis labels are independently typed, and each permits a reserved fresh ID.

A pair of lists is an ordered certificate when query i accepts witness i and rejects each later witness. Each menu yields such a certificate by selecting one original record per productive query and removing queries without winners. Conversely, every listed query is first accepting on its witness. The queries and records are distinct because an earlier query rejects every later witness.

The matrix evaluating (r−x)(c−y)(s−z) on the ordered queries and witnesses is triangular with a nonzero diagonal. Its columns lie in an at most eight-dimensional space by the eight squarefree monomials. Consequently capacity is at most eight. Independent axis bijections preserve equality, ordered certificates and the fresh labels.

## Normalize and find a local obstruction

For a square L, let R(x) be the row carrying x in column 0, and C(y) the column carrying y in row 0. Then x*y=L(R(x),C(y)) is a loop with identity e=L(0,0). It suffices to work in this loop. If L was an isotope of an abelian group, write its normalized loop law as x*y=γ⁻¹(α(x)+β(y)) for bijections to a group. From the two identity laws, α(x)=γ(x)−β(e), β(y)=γ(y)−α(e), and γ(e)=α(e)+β(e). Thus x↦γ(x)−γ(e) is a group isomorphism. Conversely an abelian normalized loop provides the requisite group isotope.

A noncommuting pair in the normalized loop can be used directly. In the commutative case write T_b(y)=b*y. Given an inequality T_b T_g(y)≠T_g T_b(y), define a new isotope x◦z=x*T_y⁻¹(z). Its identity is y because the normalized loop is commutative. The two inputs T_y(b) and T_y(g) now satisfy
`T_y(b) ◦ T_y(g)=(y*b)*g=T_g T_b(y)` and
`T_y(g) ◦ T_y(b)=(y*g)*b=T_b T_g(y)`.
The two outputs differ. The isotope changes only the column map.

Here is a self-contained recognition routine with a violating point. Greedily choose T_g with g outside the current orbit of e under selected translations. Check T_g on every point against each old generator, returning a violating point if any pair fails to commute. Otherwise the orbit under all selected generators grows by at least a factor of two. In fact the old orbit H and its image T_g(H) are disjoint orbits under the old generator group since T_g commutes with it, and g=T_g(e) is outside H. A forward traversal computes the orbit of these permutations since inverses are positive powers for finite permutations. Thus there are at most floor(log₂ n) successful additions and at most one failed addition. Each check or traversal at stage k costs O(nk).

When the orbit is full, retain its forward spanning tree rooted at e. For every b and every tree edge y→T_g(y), verify T_b(T_g(y))=T_g(T_b(y)). A failure gives just the required translation inequality. If all equalities hold, let W_x be the ordered composition along the tree path to x, so W_x(e)=x. The tree equalities yield T_b(x)=W_x(b) by induction down the tree. The generator permutations commute, therefore W_x(b)=W_xW_b(e)=W_bW_x(e)=W_b(x). Thus T_b=W_b on the whole set for every b. All translations commute. In a commutative loop that implies associativity, since a*(b*c)=T_aT_c(b)=T_cT_a(b)=(a*b)*c. The full tree scan takes n(n−1) tests in the abelian branch. All orbit work together takes O(n log² n) ⊆ O(n²). This is a self-contained implementation for the recognition step, whose quadratic bound and constructive identity checking are already known from the sources supplied by the coordinator.

## Recover the original optimum

On the abelian branch the retained group-table theorem gives an upper bound of seven. In brief, an ordered eight-record certificate has seven tail records in three fibers at the first query. In an abelian group, after translation these fibers are (0,u,u), (u,0,u), (u,t−u,t). Their label coincidences decompose into orbits under u↦t−u. The retained proof transfers the seven records to a cyclic or elementary abelian two-group, preserving equality of every used axis label and the anchor. On either target one of the eight squarefree features is linearly dependent by z=xy or z=x+y in a field embedding. Seven is attained by the retained seven-pair construction, extended verbatim to any loop because it uses only identity entries, one row solution and injectivity. The algorithm uses the original normalized square for the certificate. [Retained result](../evidence/group-table/PROOF.md)

For the other branch, let * now denote the noncommutative normalized isotope and e its identity. Choose a,b with a*b≠b*a and orient them so t=a*b differs from e. This is always possible by noncommutation. The labels e,a,b are distinct and t differs from each of them, using row and column injectivity. Let c solve b*c=t. The label c differs from e and b by uniqueness in a row or column, and differs from a by noncommutation. Choose d outside {e,a,b,t} with d*a≠t. Only one row solves d*a=t, so at most five rows are excluded and order six suffices. Let v solve d*v=t. Then v avoids e,a,b,c, because the four equalities would force respectively d=t, d*a=t, d=a, d=b.

| Query | Witness row and column | Witness symbol |
| --- | --- | --- |
| (e,e,t) | (a,a) | a*a |
| (b,b,a) | (d,v) | t |
| (a,a,b) | (b,c) | t |
| (e,e,b) | (a,b) | t |
| (e,b,b) | (a,e) | a |
| (e,b,a) | (b,e) | b |
| (fresh,b,b) | (e,a) | a |
| (fresh,fresh,fresh) | (e,b) | b |

Each query avoids its own witness by the displayed inequalities, including a*a≠a*b by row injectivity. The first query hits the tail by row e, column e or symbol t. For rows 2 through 7 of the certificate, a hitting axis for each successive later record is, respectively:

- Row 2 uses row, column, symbol, row, symbol, column.
- Row 3 uses row, row, symbol, column, symbol.
- Row 4 uses column, column, row, row.
- Row 5 uses symbol, row, row.
- Row 6 uses symbol, column.
- Row 7 uses column.

This is the archived nonabelian group motif with all group-specific inverse and conjugation operations replaced by Latin division and with the t=e orientation checked explicitly. Symbols keep their incoming IDs. Lift queries by the original row and column maps, composed with the new column map when used, and send the fresh option to itself. Lift witnesses by the same maps and their computed native symbol. These bijections preserve hit and avoidance decisions. The second normalization takes O(n²) with a single inverse-permutation scan and one table pass. Selecting the constant-size certificate takes O(n), and lifting takes O(1). Input validation and the first normalization each take O(n²), with O(n²) words including input and normalized matrices.

## Scope of representation

The representation retains the coordinate incidence structure through reversible independent permutations. It discards the original axis ordering during search, retaining explicit maps for lift, and it never needs to retain the behavior of entire candidate menus. Its structural obstruction is two disagreeing products or two disagreeing translations at one point. The proof certifies the optimal objective, original witness membership, first-winner semantics, and the stated bounds. It supplies no asymptotic improvement over ordinary abelian-isotopy recognition. The claims concern menu optimization on Latin supports, with the previous group-only result as a special case.
