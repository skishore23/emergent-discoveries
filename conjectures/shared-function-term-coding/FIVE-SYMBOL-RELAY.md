# Five symbols in the original shared relay

Let one table $f:\{0,1,2,3,4\}^2\to\{0,1,2,3,4\}$ serve the
four encoders. Each encoder sees just its row and column labels. The
receiver sees the ordered four symbols. Use the table

```text
44022
41234
34410
03123
21013
```

For example, with rows 0 and 1 and columns 0 and 1 the encoders produce
$(4,4,4,1)$. Enumerating all ordered choices of two row labels and two
column labels, including repeats, gives 399 distinct outputs. Of the
625 inputs, 312 have singleton fibers. The published quadratic gives
365 distinct outputs, as does the best table in the class below.
[Riis and Gadouleau, §VI](https://arxiv.org/html/1012.5224v3#S6) ·
[Literal witness replay](reproduction/five-symbol/verify-five.py)

## Exact maximum with permutation rows

The maximum image size is **365** if every row is a permutation of the
five output symbols. The same maximum holds for invertible affine rows
$y\mapsto ay+b$ over $\mathbb F_5$.

To exhaust the first class, choose a row and apply its inverse as a
common column relabeling, making the chosen row the identity. Relabeling
the input columns preserves the ordered output set. Move that row to
the first position by relabeling the input rows. If two rows are the
same, replace one with an unused permutation. Every previous output
using the replaced row can still be obtained using the surviving copy
in each position. Thus we can find a maximizing table with five distinct
rows and the identity first. The other four can be sorted using input
row symmetry. There are exactly $\binom{119}{4}=7,940,751$ tables in this
cover. The same argument works within the affine class since composing
with the inverse of an invertible affine row preserves that class, and
there are $\binom{19}{4}=3,876$ tables in its cover.

One search forms the square of the set of attainable column signatures
for each pair of rows. A separate replay enumerates four increasing
permutation indices and explicitly packs the four-entry outputs of
all ordered column pairs into a bit set. Both give 365 in both classes.
Rows `01234`, `02413`, `10432`, `12340`, `43210` attain 365 in the
invertible affine class. The Python verifier evaluates the displayed
witnesses directly on all 625 inputs. Transposition preserves image size,
so the permutation-column maximum is 365 as well. Every unrestricted
maximizer therefore has a nonpermutation row and a nonpermutation column.
[First computation](reproduction/five-symbol/search-five.cpp) ·
[Separate exhaustive replay](reproduction/five-symbol/replay-permutation-rows.cpp) · [Recorded tables](reproduction/five-symbol/five-witness.txt)

## Unrestricted bounds and the convergence question

A single recoloring in the 365-output permutation optimizer creates a
within-row repeat and increases its image to 367. The five-symbol witness
uses additional output shapes while avoiding every marked output on
distinct indices. [Local collision accounting](LOCAL-COLLISIONS.md)

The repeated-input argument gives $D_5\le445$. The 225 inputs with a
repeated row or column label can reach only the 45 outputs with equal
rows or equal columns. The other 400 inputs can add at most 400 outputs.
This earlier search gave $399\le D_5\le445$. The follow-up
computes $D_5=401$ by exhaustive orbit pruning. [Exact value](EXACT-D5.md) The search found the lower
witness by a deterministic finite run. A complete pass over single-line
replacements and two-cell recolorings left its score unchanged. Publication priority remains open.
[Riis, §8.4](https://arxiv.org/html/2601.16614v1#S8.SS4)

For binary-field sizes $q$, the trace-shift construction gives the
exact deficit $3q^3-5q^2+2q$. The universal lower bound on the optimal
image deficit is $2q^3-3q^2+q$. Thus the cubic coefficient remains between
two and three along these sizes. These bounds address image size. The
number of uniquely recoverable inputs is a separate quantity.
[Trace-shift count and proof](TRACE-SHIFT.md)

## Reproduction

From `reproduction/five-symbol/`, with a C++20 compiler and Python 3 installed, run

```sh
build_dir=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror search-five.cpp -o "$build_dir/search-five"
"$build_dir/search-five" | diff -u five-witness.txt -
c++ -std=c++20 -O3 -Wall -Wextra -Werror replay-permutation-rows.cpp -o "$build_dir/replay"
"$build_dir/replay" | diff -u five-replay.txt -
python3 -B verify-five.py
```
