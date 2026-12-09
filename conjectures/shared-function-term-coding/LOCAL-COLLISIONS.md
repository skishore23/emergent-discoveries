# How local repeats change the five-symbol relay image

In the 399-output table, take rows 0 and 1 and columns 0 and 1. Each
encoder reads only its cell and sends its symbol. The receiver sees
$(4,4,4,1)$ in row order. The three copies of 4 occur at the same
corner and its two neighbors. Reversing either index puts the 1 in a
different position. The other seven rectangles with three equal
entries give different pairs of symbols, so all 32 of these ordered
outputs have one preimage. The 365-output permutation-row optimizer
can never emit this shape on distinct indices.
[Witness tables](reproduction/five-symbol/five-witness.txt) · [Literal replay](reproduction/five-symbol/verify-local-collisions.py)

Call a word **marked** if its rows or columns are equal. For unmarked
words, count equal adjacent entries across the four horizontal or
vertical edges. The 399 table sends every one of the 400 distinct-index
inputs to an unmarked word, confirming the independent observation.

| Distinct outputs | 399 table | Permutation optimizer | Published quadratic |
| --- | ---: | ---: | ---: |
| Marked | 45 | 45 | 45 |
| No adjacent equality | 194 | 224 | 120 |
| Exactly one horizontal equality | 52 | 0 | 80 |
| Exactly one vertical equality | 76 | 96 | 80 |
| Three equal entries | 32 | 0 | 40 |
| Total | 399 | 365 | 365 |

Against the permutation optimizer, admitting horizontal repeats gains
52 images in the newly available one-equality class and 32 in the
three-equal class. It also gives up 20 images with one vertical equality
and 30 with no adjacent equality. Against the published quadratic, the
largest change is the gain of 74 in the no-equality class. These are exact
comparisons of two whole tables. They do not give a causal effect for a
proposed individual cell edit.
[Recorded counts](reproduction/five-symbol/local-collisions.json) · [Published quadratic, §VI](https://arxiv.org/html/1012.5224v3#S6)

## One repeated entry can improve a permutation optimum

In the 365-output permutation table, replace the 4 at row 1, column 3
with 0, using zero-based indices. Row 1 changes from `02143` to `02103`,
so its 0 now occurs in columns 0 and 3. Taking ordered rows 1 and 0
and columns 0 and 3 gives the new word $(0,0,0,3)$. The full image
grows from 365 to 367 under this single edit. The comparison holds the
other 24 cells and all legal inputs fixed.

| Output shape | Gained | Lost |
| --- | ---: | ---: |
| Marked | 0 | 0 |
| No adjacent equality | 14 | 24 |
| Exactly one equality | 12 | 4 |
| Three equal entries | 4 | 0 |
| Total | 30 | 28 |

This is the only improving recoloring among the 100 single-cell edits
of that table. The two retained permutation optima are related by row,
column, and output relabeling, so their best edits describe the same
example. The check includes every edited table's transpose. The edit
establishes a strictly beneficial local collision at an optimum of the
permutation-row class. The scope is this finite optimum and its relabelings. [All paired scores](reproduction/five-symbol/local-collisions.json)

## An exact overlap cost for local repeats

For any table on $n$ symbols, write $S$ for the total ordered equal-symbol
pairs at distinct positions in all rows and columns. For $a\ne b$, let
$L_{ab}$ count unordered-index rectangles with three entries $a$ and one
entry $b$. Set $L=\sum_{a\ne b}L_{ab}$ and $Q=|\{(a,b):L_{ab}>0\}|$.
Each rectangle contributing to $L_{ab}$ gives the same four ordered
words, one for each position of the $b$. Thus it takes a previously
unused completion pair $(a,b)$ to add any three-equal outputs. There
are exactly $4L$ inputs and $4Q$ images in this class.

Let $W$ count adjacent-equality incidences on distinct-index inputs
that give marked words. Let $E_1$ be the excess of inputs over outputs
in the class with exactly one adjacent equality. Let $H_M$ and $H_0$
count the unattained marked and no-equality words respectively. The
image deficit $\Delta=n^4-|\operatorname{im}T_f|$ is exactly

$$
\Delta=4n(n-1)^2-2(n-1)S+8L-4Q+W+E_1+H_M+H_0.
$$

To count all adjacent-equality incidences of distinct-index inputs,
choose an ordered local repeat, a position for its row or column, and
one of $n-1$ opposite lines. This gives $2(n-1)S$ incidences. The
three-equal class consumes $8L$ incidences, the marked class consumes
$W$, and the single-equality class uses one incidence per input. These
are all possibilities since two opposite equalities give a mark and
two adjacent equalities force a triple. Therefore the single-equality
image count is $2(n-1)S-8L-W-E_1$. There are $2n^2-n$ possible marked
words. For a no-equality word, choose its first entry in $n$ ways. If
the opposite entry equals it, the other entries give $(n-1)^2$ choices.
Otherwise there are $(n-1)(n-2)^2$ choices for all remaining entries.
So there are $n(n-1)(n^2-3n+3)$ possible no-equality words. Adding the
attained counts from the four classes proves the identity.

At fixed $S$, each three-equal rectangle consumes eight incidences
and supplies at most four distinct outputs. Its direct image gain
has a quadratic ceiling $4n(n-1)$. For a sequence with $S/n^2\to s$
and $L/n^3\to\ell$, the identity and $Q\le n(n-1)$ give

$$
\liminf \Delta/n^3\ge4-2s+8\ell.
$$

Repeated-index inputs alone contribute at least $2n^3-3n^2+n$ to
excess. The three-equal class is disjoint from them in both inputs and
outputs, and contributes $4(L-Q)$ more. This yields the additional
coefficient bound $2+4\ell$. For example, with $S=(1+o(1))n^2$, a
construction at $\Delta\le (3-\eta+o(1))n^3$ must have
$L\le((1-\eta)/8+o(1))n^3$. A cubic improvement can come from more
distinct single-equality images or fewer losses in the no-equality
class. The triple images cannot supply that improvement directly.
When $S=O(n^2)$, the exact identity also gives a sufficient test:
with all terms normalized as in the identity, the coefficient is
$4-2S/n^2+(8L+W+E_1+H_0)/n^3+O(1/n)$.

## Which collisions can be explained by reversing a native index pair?

The next identity uses every preimage of an unmarked word $u$. Form a
bipartite multigraph by giving each preimage an edge from its unordered
native row pair to its unordered native column pair. Write $m_u$ for
its number of edges, $v_r,v_c$ for its vertex counts in each part,
$k_u$ for its number of connected components, and
$\beta_u=m_u-v_r-v_c+k_u$ for its cycle rank. Then

$$
m_u-1=(m_u-v_r)+(m_u-v_c)-\beta_u+(k_u-1).
$$

The first two terms measure collisions concentrating on a shared
unordered row or column pair. The last term counts the excess that
survives even after joining all such preimages. These terms yield
$46=2+6-2+40$ for the 399 table and $80=80+16-16+0$ for the
permutation optimizer. The 399 table cuts same-pair clashes enough to
offset its additional collisions between different components.

Suppose the table is mark-free on distinct indices as the 399 witness
is. Equivalently, any two distinct rows agree in at most one column and
any two distinct columns agree in at most one row. For a fixed ordered
pair of native columns, distinct rows then give distinct two-symbol
signatures, so a given output can use that column order at most once.
Each unordered pair offers at most two orders. Transposing proves the
same bound on the row side. Thus every connected component is a path
or cycle, including a cycle formed by two parallel edges. The latter
occurs precisely when one unordered rectangle is an alternating
two-symbol checkerboard. That rectangle creates two such cycles, one
for each alternating word. Let $J$ count these rectangles over the
whole table, and set $R=\sum_u(m_u-v_r)$ and $C=\sum_u(m_u-v_c)$.
A path with $e$ edges contributes $e-1$ to $R+C$ and a cycle contributes
its length. Since all cycles other than parallel pairs have length at
least four, the total cycle rank is at most $(R+C)/4+J$. Consequently
the combined unmarked excess is at least $3(R+C)/4-J$ and at least
$\max(R,C)$ by the two individual projections.

There is also a direct way to count $C$ before constructing any fiber
graph. For each unordered column pair, choose one order and let $B$ be
its set of distinct row signatures. Let $j=|B\cap B^\mathrm{rev}|$
where `rev` swaps the two output symbols. A word is produced in both
column orders exactly when its two ordered row signatures are distinct
members of this intersection. Hence $C$ is the sum of $j(j-1)$ over
native column pairs. In the mark-free case, $j=2t+d$ where $t$ is the
number of alternating checkerboards using that column pair and $d$ is
one if a repeated-symbol signature occurs, zero otherwise. The result
for $R$ follows by transposition. This extends the reversal test to
mark-free tables with noninvertible rows and columns. In particular,
a mark-free family at deficit $2n^3+o(n^3)$ must have $R,C=o(n^3)$,
so checkerboards cannot concentrate with a cubic sum of squared counts
on either native pair partition.

These identities are paper proofs with fixed-table replays. The exact
unrestricted five-symbol maximum and the sharp cubic coefficient remain
open. The scripts enumerate the known tables only.

```sh
cd reproduction/five-symbol
python3 -B verify-local-collisions.py | diff -u local-collisions.json -
```
