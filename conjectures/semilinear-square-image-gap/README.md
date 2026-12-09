# Conjecture: A cubic image loss for semilinear shared-table squares

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

A sender knows its row label and its column label. Each of the four
senders applies the same table, and the receiver sees the ordered
square. For instance, suppose the rows labeled $1$ and $\omega$ over
$\mathbb F_4$ have maps $y\mapsto y+1$ and $y\mapsto y+\omega$.
Columns $0,1$ give the two observed rows $(1,0)$ and
$(\omega,\omega+1)$. Interchanging the input row labels and adding
$1+\omega$ to both column labels gives the identical ordered square.
This is one symmetry that a general semilinear table must account for.

Let $K$ be a binary field of size $q=2^m$. Each row can choose its own
nonzero slope, intercept and Frobenius exponent, with
$f(x,y)=a_x y^{2^{e_x}}+b_x$. The ordered square has $q^4$ inputs,
including all repeated rows and columns. Write $\Delta$ for the
difference between $q^4$ and its image cardinality.

The exact statement asserts a universal natural constant $C$ such that
for every integer $s$ with $q\le s^4$,

```math
5q^3\le 2\Delta+C(m+1)^2s^{11}.
```

In particular the leading lower coefficient is at least five halves
along all binary field sizes. The elementary repeated-input obstruction
gives coefficient two for arbitrary tables. The stronger estimate is
for semilinear rows, including mixed exponents and composite extension
degrees. The original unrestricted coefficient remains open.

## The collision mechanism

For distinct input columns, the two observed rows are ordered pairs
$s,u$ of distinct symbols. An output is attained precisely when some
relative map $g_zg_x^{-1}$ takes $s$ to $u$. An original preimage
is recovered by taking a representing row pair and applying the first
row's inverse to both entries of $s$. A loss bounded at cubic order
allows only $O(q)$ repeated relative-map occurrences and only
$O(q^3)$ excess output incidences. Each exponent class supplies at most
one relative map per specified mapping of ordered pairs.

Translation-shaped outputs have second observed row $s+c$, for a
nonzero $c$. To create one, the difference of the two row functions
must take the same value on two columns. For mixed exponents $r\ne0$,
this is possible only if the relative slope has norm one to the fixed
subfield of the $r$-th Frobenius. A large number of these mixed pairs
would force many exponent-zero relatives of the same norm type, by
Cauchy–Schwarz on the original slope-norm and exponent buckets.
Those two kinds of relative maps agree either nowhere or at a set of
points of size equal to the fixed subfield. The resulting ordered
pair collisions would exceed the cubic budget. Thus nonconstant row
differences supply only a subcubic number of translation shapes, even
when the extension degree is composite.

A pair whose difference is a nonzero constant can supply at most
$q(q-1)$ translation shapes. Its reversed row orientation creates
all of those shapes again, causing the same number of internal
collisions in the original input region for that row pair. If few
such pairs exist, most of the $(q-1)q(q-1)$ translation patterns
are absent from the image. If many exist, their orientation collisions
already force the additional cubic loss. The two bounds share the
baseline repeated-input deficit, and averaging them yields the
coefficient five halves.

Affine semilinear permutation arrays give the prior fixed-point and
Hamming-distance context. This problem also constrains their occurrence
as quotients of one shared list of rows and counts losses for the original
ordered square. Priority remains for external review.
[Term coding and dispersion](https://arxiv.org/html/2602.08110v2#S5) ·
[Affine semilinear permutation arrays](https://arxiv.org/abs/1511.04494) ·
[Finite nearfields and sharply two-transitive groups](https://www.degruyterbrill.com/de/document/doi/10.1515/jgth-2017-0004/html)

## Formal reproduction

The checked statement is generated from the pinned Lean source. The
build script takes the path to a **built** Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the `bin` directory of the
Lean 4.36.0 toolchain. It checks the statement SHA before building,
checks the theorem axiom allowlist, performs a separate kernel replay
of each module, and compares the generated claim to this draft.

```sh
bash formal/replay_lean.sh /path/to/mathlib /path/to/lean-4.36.0/bin
```

[Exact formal claim](formal/CLAIM.txt) · [Clean replay](formal/FULL-REPLAY.log) ·
[Independent original-semantics review](formal/POST-BUILD-REVIEW.md)
