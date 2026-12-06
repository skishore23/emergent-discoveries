# Original-witness capacity of finite group tables

Let a nonempty finite group G have its multiplication table supplied with
the same integer IDs on all three axes. An original record is (x,y,xy).
A query accepts the record when its row, column and symbol each differ
from the respective coordinate. Each query coordinate may also be a
fresh ID absent from the table. An ordered menu selects the first
accepting query on each record, if any. Capacity counts the maximum
number of distinct queries selected.

**Theorem.** The capacity is 1 at order 1, 4 at order 2, 7 for abelian
groups of order at least 3, and 8 for nonabelian groups. An optimal menu
with original private records can be recovered in deterministic
O(|G|²) time from a promised group table.

## Ordered witnesses and scalar bounds

An ordered certificate consists of query/record pairs. Each query accepts
its own record and rejects every later record. From a menu choose one
record for each selected query, in menu order. In the other direction,
the pair conditions make each listed query the first on its own record.
Taking any subsequence preserves the conditions. For a fixed ordered
list of records, a query value on an axis matters only through its
equality class among those records, with a fresh value for the empty class.

Embed the labels on each axis into a field, injectively on that axis.
Evaluate (r-x)(c-y)(s-z) for query (r,c,s) and record (x,y,z). The ordered
certificate gives a triangular matrix with nonzero diagonal. The rows
are combinations of the evaluations of the eight squarefree monomials
in x,y,z, giving capacity at most eight. This general skew Hamming
bound is prior art. If the group is cyclic, choose a faithful complex
character on all three axes (and a separate value for a fresh label).
Then z=xy in field notation and two of the eight monomial evaluations
coincide, giving at most seven. If the group is elementary abelian of
exponent two, identify it additively with a finite field of
characteristic two. Enlarge the field for a fresh label. Now z=x+y,
again giving at most seven. These two scalar bounds alone leave many
finite abelian groups untreated.

## The abelian upper bound

Suppose an abelian group has eight certified records, in order with
queries. Use additive notation. If the first query has any fresh
coordinates, pass to a larger abelian group by embedding G into
G × C2 and replacing that fresh value by any outside element on
its axis. The ordered certificate on its recorded rows is preserved
by these replacements (query-only labels on later queries can still
use a fresh label). Translate the row and column coordinates by
subtracting the first query's row and column, respectively, and subtract
their sum from the symbol coordinate, keeping fresh later labels fresh.
The first query is now (0,0,t). Its seven later records belong to the
union of three families indexed by u:

    A(u) = (0, u, u)
    B(u) = (u, 0, u)
    C(u) = (u, t-u, t).

We transfer just these seven records, preserving the full equality
pattern on each axis, as well as equality to (0,0,t) coordinate by
coordinate. Write J(u)=t-u. It is an involution, and the
distinguished orbit containing 0 and t is a singleton if t=0,
otherwise a two-cycle. Map this orbit to the distinguished orbit in
the target, identifying 0 with 0 and t with the target t. This preserves
all center equalities and all overlaps between the three families on
that orbit, including when distinct formulas describe the same record.

Here are the equality rules outside the distinguished orbit. Family A
always has row 0, B always has column 0 and C always has symbol t.
The other labels in A(u) and B(u) are u, and in C(u) are u and J(u).
Thus records from different nondistinguished orbits have no matches
except the constant center within each family. They have no additional
matches to records in the distinguished orbit. Within a two-cycle,
mapping u to either member of a fresh target two-cycle and J(u) to
its partner preserves all equalities. For a fixed point u outside
the distinguished orbit, the only possible pairwise matches between
families are symbol for A/B, row for B/C and column for A/C. If only
one family is present, put it at either member v of a fresh target
two-cycle. If only A and B or only B and C are present, put both at
v. If only A and C are present, put A at v and C at J(v).
The designated match is preserved and no other match can occur.
If all three are present, put them at a fresh target fixed point.
All target orbits assigned in these rules are distinct.

Each fixed point requiring a fixed-point image consumes three records.
For t≠0, choose an arbitrarily large even cyclic target with t'=2.
There are exactly two fixed points of u↦2−u and as many two-cycles
as needed. For t=0 with at most one nondistinguished fixed point
requiring a fixed-point image, use an arbitrarily large even cyclic
target with t'=0. It has one available nondistinguished fixed point.
For t=0 with two such fixed points, the triples consume six of the
seven records. Use an arbitrarily large elementary abelian 2-group
with t'=0, in which every point is fixed. The one remaining record
is in the distinguished orbit or is the only record in its own
orbit. In the latter case assign its family to a fresh nondistinguished
fixed point. These cases cover every set of seven, even with multiple
original fixed points or with more than one coordinate matching
the first query on the same record.

The later queries can be transferred using the retained coordinate
equality classes among these seven records, and using a fresh value
where their class is empty. Pick any first record in the large target
table with row and column both nonzero and symbol unequal to t'.
Such a record exists since for any nonzero row at most two columns
are forbidden. Prepend it with query (0,0,t'). The first query
rejects every transferred record, the later queries still satisfy
their ordered witness conditions, and the first query accepts its
new witness. This gives eight in a scalar target with bound seven,
a contradiction. The transfer only concerns the proof of the upper
bound. The output procedure uses the original table throughout.

## Native witnesses

For order one use three fresh labels. For order two there are four
records and any two distinct records share a coordinate by the group
law. On each axis complement the witness label in the two-element
alphabet. The resulting query accepts only that witness, so all four
win.

For order at least three write the group multiplicatively and denote
the identity by e and a fresh label by *. Pick any distinct nonidentity
a,b and any y outside {e,a⁻¹}. The following seven pairs work in any
group of this size. The witness column lists its original row and
column, with the symbol given by their product.

| Query | Witness row and column |
| --- | --- |
| (e,e,e) | (a,y) |
| (e,e,*) | (a,a⁻¹) |
| (e,a,a) | (b,e) |
| (e,*,e) | (a,e) |
| (a,e,a) | (e,b) |
| (*,e,e) | (e,a) |
| (a,a,*) | (e,e) |

In the first pair y differs from e and ay differs from e. The
second query hits the remaining witnesses by row or column e.
The third hits (a,e,a) by symbol and the remaining records by row e.
The fourth hits all its targets by row e. The fifth hits (e,a,a)
by symbol and (e,e,e) by column. The sixth hits the last by column.
Each query avoids its own witness on all axes.

If the group is nonabelian choose a,b with ab≠ba, put t=ab and
c=b⁻¹ab. The three labels e,a,b are distinct, t differs from e,a,b,
and c differs from e,a,b. For c≠a use noncommutation, for c≠e use
t≠b, and for c≠b use a≠b. Choose d outside
{e,a,b,t,ta⁻¹}. Such d exists since a nonabelian finite group has
order at least six (the orders below six are prime or four, besides
one, and every group of order four is abelian). Set v=d⁻¹t.
Then v avoids e,a,b,c, since the respective equations would force
d to be t,ta⁻¹,a,b. Use these eight pairs.

| Query | Witness row and column |
| --- | --- |
| (e,e,t) | (a,a) |
| (b,b,a) | (d,v) |
| (a,a,b) | (b,c) |
| (e,e,b) | (a,b) |
| (e,b,b) | (a,e) |
| (e,b,a) | (b,e) |
| (*,b,b) | (e,a) |
| (*,*,*) | (e,b) |

The symbols are a²,t,t,t,a,b,a,b. The first query avoids (a,a,a²)
because b≠a, and hits the tail by row e, column e or symbol t.
For the second query the six later witnesses match respectively
on row, column, symbol, row, symbol, column. For the third query
the five later witnesses match on row, row, symbol, column, symbol.
The fourth hits the tail by row or column e. The fifth hits the
three later witnesses by symbol, row, and row, respectively.
The sixth hits by symbol and column, and the seventh hits by column
or symbol. Each query avoids its own witness on all axes by the
listed inequalities. Thus all eight queries win on the original table.

The implementation finds the identity by looking up the column whose
entry in row 0 is 0. Commutativity requires one scan of all unordered
ID pairs, which also finds a noncommuting pair if present. Solving a
row equation uses a single row scan. Even scanning a row for every
candidate d takes at most quadratic time. The input is promised to
be a group and the algorithm does not check associativity.
