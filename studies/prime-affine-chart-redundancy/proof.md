# Linear redundancy at every prime-numerator rational boundary

Let \(p\) be prime and \(2\le q<p/2\) be an integer. Identify the
native vertices of \(E_{p/q}\) with \(\mathbb F_p\), where a pair
of labels is distinguishable at cyclic distance at least \(q\).
Let the native domain be any affine space \(x_0+V\subseteq\mathbb
F_p^n\). Each output uses one circle coordinate with strict
separation above \(q/p\). Its bin of width \(1/p\) is assigned by an
affine map to \(\mathbb F_p^m\). Its position within the bin may
depend on the entire original word. Assume the resulting chart
preserves all distinguishable native pairs.

Then \(r=m-\dim V\) and the width satisfy
\[
 m\le q\bigl(\log_{3/2}p+\log_2 p\bigr)r.
\]
Thus all these boundary charts need linear redundancy, regardless of
the bin-coordinate mixing, check-column multiplicities or placement
of the within-bin offsets. At \(m=n+o(n)\) their native domain density
is exponentially small. The proof extends the two-sumset idea from
the original pentagon by a signed \(q\)-witness argument.
[Pentagon proof](ternary-basis-frontier.md)

## Native one-threshold constraint

Write \(D=\{-(q-1),\ldots, q-1\}\) in \(\mathbb F_p\).
For two actual output coordinates in bins whose difference belongs to
\(D\), the signed modular displacement has size less than \(q/p\)
after adding their within-bin offset difference. They cannot
distinguish. If the forward bin difference is \(q\), its forward
displacement is strictly between \((q-1)/p\) and \((q+1)/p\).
Since \(p\ge2q+1\), strict separation in that coordinate occurs
exactly when its within-bin offset increases. The bin difference
\(-q\) gives the reversed condition.

Let \(L\) denote the linear part of the bin map on \(V\).
A nonzero \(v\in\ker L\) could be multiplied by a nonzero field
scalar to make some native coordinate equal to \(q\), contradicting
preservation because its bin difference would be zero. Thus
\(L\) is injective. Let \(W=L(V)\), \(S:W\to V\) its inverse and
\(A\) a rank-\(r\) parity check for \(W\). If \(w\in W\) has all
coordinates in \(D\) except possibly one equal to \(q\) or \(-q\),
then
\[
 S(w)\in D^n. \tag{1}
\]
Otherwise the \(p\) steps in the affine source line with direction
\(S(w)\) must all be preserved. Their common output bin difference
is \(w\). Without the exceptional position none can distinguish.
With the exceptional position, the strict signs require offsets
to increase or decrease around the whole cycle. This remains
impossible with arbitrary global choices of the offsets.

## Binary sets and a signed \(q\)-witness contradiction

For a set \(T\) of output positions, write \(Q_T\) for the binary
subset sums of the corresponding actual columns of \(A\).
Starting with no selected positions, add an available position
while its addition multiplies \(|Q_T|\) by more than \(3/2\).
Then \(|T|\le r\log_{3/2}p\), and every unused column \(a_i\)
satisfies \(|Q_T\cap(Q_T+a_i)|\ge |Q_T|/2\).
Repeat the procedure \(q\) times on the remaining positions and
obtain disjoint \(T_1,\ldots,T_q\). Let \(R\) be the unused
positions. Each of the \(q\) intersection bounds holds for all
\(i\in R\).

Extend \(S\) linearly to \(\Lambda:\mathbb F_p^m\to\mathbb F_p^n\).
For \(T_j\), consider relations \(w\in\ker A\) with coefficients
\(\{-1,0,1\}\) supported on \(T_j\) and at most one optional
coefficient \(+1\) on \(R\). Each coordinate row \(\lambda\) of
\(\Lambda\) vanishes on the whole relation family for some \(j\).
If it did not, choose \(q\) witnesses \(w_j\) of nonzero value.
Every signed sum with coefficients \(-1,0,1\) has coefficients
\(\{-1,0,1\}\subseteq D\) on the \(T_j\), because the sets are
disjoint. On \(R\) its coefficients are between \(-q\) and \(q\).
Reaching either endpoint requires all \(q\) witnesses to choose the
same position, so only one position may reach an endpoint. Thus
every signed sum obeys (1). But Cauchy–Davenport applied to the
\(q\) three-element sets \(\{0,\lambda(w_j),-\lambda(w_j)\}\)
gives at least \(\min(p,2q+1)\) possible signed values, exceeding
\(|D|=2q-1\). This contradicts (1).

Partition the rows of \(\Lambda\) into the \(q\) groups
\(\Lambda_j\) according to a choice of a vanishing family.
The lifted set
\[
 F_j=\{(Au,\Lambda_j u):u\text{ binary and supported on }T_j\}
\]
projects bijectively onto \(Q_{T_j}\). Two binary representations
of one syndrome differ by a relation. For \(i\in R\), if \(s\) and
\(s+a_i\) have binary representatives \(u,v\) in \(T_j\), then
\(u+e_i-v\) is a relation. The lifted set therefore overlaps its
translation by \(b_i=(a_i,\Lambda_je_i)\) on at least half its points.

## Entropy of the lifted translations

Let \(F\) be any finite nonempty subset of an \(\mathbb F_p\)-space,
and let \(b\) be a nonzero translation direction. On a line parallel
to \(b\), a nonempty proper fiber of size \(k\) contributes at most
\(k-1\) points of \(F\cap(F+b)\). Its entropy for a uniform point
conditional on the line is \(\log k\). For every integer \(k\ge1\),
\(\log k\ge 2(1-1/k)\log2\), with equality for \(k=1,2\).
A full fiber contributes overlap one and has entropy \(\log p\ge
2\log2\). Averaging over lines gives
\[
 H(Z_b\mid Z_{-b})\ge
    2\log2\cdot |F\cap(F+b)|/|F| ,
\]
for a uniform point \(Z\) and coordinates using \(b\) as one basis
direction. For any \(t\) independent directions with overlap at
least half, complete them to one basis. The sum of the \(t\)
conditional entropies is at most the full entropy, by conditioning
and the chain rule. Hence \(t\le\log_2|F|\).

Apply this rank bound to the lifts on \(R\). Each set \(F_j\) has at
most \(p^r\) points, so \(\operatorname{rank}(A_R,(\Lambda_j)_R)
\le r\log_2 p\). The full stacked matrix \((A,\Lambda)\) is
injective, because its common kernel lies in \(W\) and is killed
by \(S\). Thus \(|R|\le q r\log_2 p\). Adding the
selected positions in the \(q\) sets proves the stated width bound.

The argument requires affine source directions and an affine bin
assignment over the prime field. It does not extend by substituting a
composite numerator or to arbitrary nonlinear charts. These
restrictions leave the original spectrum problem open.
