# Conjecture: Universal collisions on shared-table even cycles

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

Each vertex of an even cycle holds one alphabet label. Every edge sees only
its endpoints and applies the same lookup table, with its left label first.
The receiver sees the ordered list of edge outputs. For example, take a
six-cycle on the two-symbol alphabet and use addition modulo two. The
all-zero and all-one inputs both produce the all-zero output. The theorem
bounds ordered pairs like these for every table, including tables with
irregular rows or columns.

## Checked theorem

Fix an alphabet of size $n\ge2$ and a cycle of length $2\ell\ge4$. Let
$M_2$ count ordered pairs of input assignments whose full ordered outputs
coincide. For every integer $s\ge0$ with $s^2\ge n-1$,

```math
M_2-n^{2\ell}\ \ge\ n^{2\ell}\left(\frac{(n-1-2s)_+}{n-1}\right)^{2\ell}.
```

The exact Lean statement uses natural numbers and multiplies through by
$(n-1)^{2\ell}$. It counts $n^{2\ell}$ identical pairs separately. Taking
$s=\lceil\sqrt{n-1}\rceil$ shows that every table has at least
$(1-O_\ell(n^{-1/2}))n^{2\ell}$ nonidentical ordered collisions. At uniform
input the probability that two independent outputs agree is $M_2/n^{4\ell}$.
Thus the result constrains collision entropy at constant precision even
when a leading alphabet exponent permits full rate.
[Generated Lean statement](formal/CLAIM.txt) · [Independent review](formal/REVIEW.md)

## Proof

Index both sides of a rectangular matrix $B$ by ordered pairs of alphabet
symbols. Its entry at $((x,x'),(y,y'))$ is one exactly when
$f(x,y)=f(x',y')$. A cycle assignment into this matrix corresponds exactly
to a pair of original assignments with equal outputs, by reading the two
coordinates at every vertex. If $\nu_a$ counts the appearances of symbol
$a$ in the table, $B$ has total mass $\sum_a\nu_a^2\ge n^3$ by
Cauchy–Schwarz.

For an $r$-by-$c$ submatrix $A$, a cycle walk staying in its two classes
has weight sum $\operatorname{tr}((AA^{\mathsf T})^\ell)$. Its value is at
least $(\sum A/\sqrt{rc})^{2\ell}$. Test the constant unit vectors in the
operator norm and bound the largest singular value's $2\ell$-th power by
the trace. On the full matrix this gives only $n^{2\ell}$.

Split both vertex classes into diagonal pairs of size $n$ and off-diagonal
pairs of size $n(n-1)$. The diagonal-to-diagonal block has mass $n^2$ and
contains exactly the identical source pairs. Let $R,C$ be the masses of the
two mixed blocks. If $R$ or $C$ is at least $n^2s$, its cycle count is at
least $n^{2\ell}$ by $s^2\ge n-1$. Otherwise the off-diagonal block has mass
at least $n^2(n-1-2s)_+$. In either case all counted pairs are nonidentical,
and the rectangular estimate gives the theorem.

The term-cut literature establishes leading dispersion exponents and
examples with full asymptotic rate but imperfect dispersion. The even-cycle
inequality is a classical extremal graph bound. The present calculation
applies it to the blocks of an equality matrix to force nonidentical pairs
for the literal shared-table cycle. The checked statement concerns the
second fiber moment. The leading image-deficit coefficient of the square
is a separate open question in this study. This draft gives provenance and
proof for scientific review. Publication priority remains open.
[Term-cut theorem](https://arxiv.org/html/1012.5224v3#S6) ·
[Current term-coding context](https://arxiv.org/html/2602.08110v2#S5) ·
[Even-cycle inequality](https://extremalcombinatorics.com/notes/sec_evenCycles.html)

## Reproduction

The replay script takes the path to a **built** Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the `bin` directory of the
Lean 4.36.0 toolchain. It checks the pinned statement digest, builds from
empty outputs, checks the allowed axioms, replays each module in the
separate kernel checker, and diffs the generated claim against the text
in this draft.

```sh
bash formal/replay_lean.sh /path/to/mathlib /path/to/lean-4.36.0/bin
```

[Build and kernel replay output](formal/replay.log)
