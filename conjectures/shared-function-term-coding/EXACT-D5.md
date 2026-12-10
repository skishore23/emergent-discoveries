# The four-term shared relay has five-symbol image maximum 401

Use one table on the alphabet `0,1,2,3,4`, displayed by rows.

```text
00112
02033
12404
24134
31413
```

Each sender sees only its pair of row and column labels. For rows 0
and 1 and columns 0 and 1, the four senders report `0,0,0,2` in row
order. The receiver has the table and output positions, so it can
compare this word with the outputs of all 625 ordered inputs. Literal
enumeration of all inputs gives **401** distinct words, of which 45
have equal rows or columns. The table gives 316 singletons and a largest
fiber of size 14.
[Literal witness verifier](reproduction/exact-five/replay_relay.py)

The maximum in Riis's exact ordered image objective is **$D_5=401$**.
The prior unrestricted witness gave 399, and the strongest all-permutation-row
control gives exactly 365. Every repeated row or column index remains
legal. The computations below give a finite upper certificate under
the original unrestricted semantics.
[Riis's objective and small values](https://arxiv.org/html/2601.16614v1#S8.SS4) ·
[Previous witness and restricted optimum](FIVE-SYMBOL-RELAY.md)

All 400 distinct-index inputs give unmarked words in the 401 table.
Compared with the 399 table, the numbers of no-equality, one-equality,
and three-equal words change from \((194,128,32)\) to \((152,160,44)\).
The single-equality outputs include 80 with a horizontal equality and
80 with a vertical equality. The three-equal class is quadratic in
alphabet size, so this finite optimum leaves the cubic question open.

## Reduction used for the upper certificate

An input with a repeated row or column label emits a marked word,
meaning that its two output rows or its two output columns are equal.
The number of possible marked words is $M=2n^2-n$. On all other inputs,
choose an unordered pair of native rows and an unordered pair of native
columns. The four orders of these pairs generate one orbit of output
words under row and column swap. An unmarked orbit has size four unless
the word is a two-symbol alternating checkerboard, in which case it has
size two. Marked orbits contribute only to the marked count.

As rows are filled, keep the union of unmarked orbits from all unordered
rectangles on those rows. If the current union has weight $u$ and
$r$ unordered rectangles remain unprocessed, then the original ordered
image has size at most $u+4r+M$. Adding a completed orbit twice never
increases $u$. The branch can be discarded as soon as this integer
bound falls below the requested threshold. All unmarked words occur
on these ordered orientations, and when calculated at a full table
the unmarked union counts their image exactly.

Row, column, and global symbol permutations preserve the score.
Fix the lexicographically smallest row-major word in each orbit of
tables under these permutations. Its rows are lexicographically
sorted. Its columns are sorted by their vertical words, so a new row
must respect the order in every column pair tied on the preceding
rows. Its output symbols occur for the first time in increasing order.
Each statement follows because a violation permits a single allowed
transformation that strictly decreases the full row-major word.

The first two rows of a smallest representative are themselves
canonical under swapping those rows, permuting columns, and renaming
colors. Otherwise extend the improving transformation to the complete
table. To canonically order columns for two fixed ordered rows, sort
by top symbol and break ties by bottom symbol. Independently enumerating
all five-element multisets of the 25 column signatures gives 118,755
two-row column multisets. Modulo symbol permutation and row reversal
these give 720 canonical seeds. Enumerate all extensions satisfying
the necessary sorted-prefix conditions. This covers the lexicographically
least representative of every complete-table class.

The faster pass adds one more necessary condition. Any other pair of
rows in a globally smallest representative has a canonical two-row
prefix at least as large as the actual first two rows. Otherwise
move that pair to the front, then apply the column and symbol permutations
that minimize it. The result is a smaller full word. Both the basic
cover and the faster one follow the same weighted-orbit upper bound.

## Executed upper and lower checks

- The basic cover scores both earlier four-symbol witnesses at 162,
  validates all 16 binary tables against literal output enumeration, and
  exhausts all 124 canonical order-four seeds at threshold 163.
- At order five, the basic cover exhausts all 720 seeds under the
  relaxed condition $M+u\ge403$. Its 21,857,484,401 attempted row
  extensions yield no complete table meeting that condition. Since
  $M=45$ and $u$ is even, all tables have $M+u\le401$.
- The stronger pair-order filter separately exhausts all 720 seeds
  at exact threshold 402, with 4,822,682,028 attempted row extensions.
  At threshold 401 it finds the table above. The literal verifier
  checks the actual image and independently checks the two-row
  canonical orbit counts.

The extension counts include discarded row candidates. They are neither
full tables nor counts of table orbits. The finite proof consists of
the cover and pruning arguments together with the executable search.
The upper computation has no standalone Lean proof. Publication
priority and outside replay remain pending.
[First pass](reproduction/exact-five/relay-search.txt) · [Basic cover](reproduction/exact-five/relay-extension.txt) ·
[Faster cover](reproduction/exact-five/relay-final.txt) · [C++ solver](reproduction/exact-five/relay-orbits.cpp)

```sh
cd reproduction/exact-five
c++ -std=c++20 -O3 -Wall -Wextra -Werror relay-orbits.cpp -o /tmp/emergent-relay
/tmp/emergent-relay 403 1
/tmp/emergent-relay 402 0 ranked
/tmp/emergent-relay 401 0 ranked
python3.13 -B replay_relay.py
```

Each C++ run has a 120-second search window on this frozen replay. A
slower host can report a timeout. A timeout does not certify a bound.
