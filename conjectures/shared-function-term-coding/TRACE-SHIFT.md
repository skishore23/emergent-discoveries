# Trace-shifted shared relay codes

> Draft for scientific review. The conditional ordered-grid count passed a
> clean Lean build, an axiom check, separate kernel replay and a post-build
> semantic review. The decoding and entropy arguments have paper review.

Take \(K=\mathbb F_4\), with \(\omega^2=\omega+1\), and choose \(c=\omega\).
For inputs \((x_1,x_2,y_1,y_2)=(0,\omega,0,1)\), each local encoder sees
only its own ordered pair and uses the same rule
\(f(x,y)=(x^2-x+\omega)y+x\). The receiver sees the ordered matrix with
rows \((0,\omega)\) and \((\omega,1)\). The two column vectors give slope
\(m=\omega\) and intercept \(e=\omega\). The equation below gives
\(x_1^2=0\), so the receiver recovers \(x_1=0\), then \(x_2=\omega\) and
\((y_1,y_2)=(0,1)\). The checked image has 136 outputs. The reciprocal
control has 124 in the same field and the unrestricted four-symbol
optimum is 162. [Exact field replay](reproduction/trace-shift/evidence.json) · [Unrestricted four-symbol replication](MANUSCRIPT.md#3-exact-small-alphabet-replay)

## Exact image and reconstruction

Let \(|K|=q=p^d\) with characteristic \(p\), let \(D(x)=x^p-x\), and choose
\(c\notin D(K)\). Such a choice exists because the additive map \(D\) has
kernel \(\mathbb F_p\). All slopes \(a(x)=D(x)+c\) are nonzero. Define the
one shared function \(f(x,y)=a(x)y+x\). Its ordered grid of outputs has
entries \(f(x_i,y_j)\), for \(r,k\ge2\). Row or column inputs may repeat.

For two rows, two different output columns determine
\(m=a(x_2)/a(x_1)\) and \(e=x_2-mx_1\). Substitute \(x_2=mx_1+e\)
in the slope equation. The result is
\[
(m^p-m)x_1^p=(m-1)c-(e^p-e).
\]
For \(m\notin\mathbb F_p\), Frobenius is an automorphism, so each pair
\((m,e)\) gives exactly one ordered row pair. The output then recovers
\(y_j=(f(x_1,y_j)-x_1)/a(x_1)\). When
\(m\in\mathbb F_p^\times\), the equation is possible only for
\(m=1\) and \(e\in\mathbb F_p\), since otherwise a nonzero
prime-field multiple of \(c\) would be in \(D(K)\). These exceptional
lines each have \(q\) possible row pairs. This also shows directly
why equal slopes give exceptional lines. Identical output columns also
have multiple preimages. Common input column zero gives the identity
row map, and common input column one gives the bijection \(x\mapsto x^p+c\).

For arbitrary \(r\), the ordered output columns lie on the affine line
\(L_x=x+K A(x)\) in \(K^r\), with \(A(x)_i=a(x_i)\). If \(L_z=L_x\),
then \(z=x+h A(x)\) and \(A(z)=mA(x)\). Substitution in every coordinate
gives
\[
m=1-h+h^p a(x_i)^{p-1}.
\]
Two distinct slopes cannot have a ratio in \(\mathbb F_p^\times\), by
the coset condition on \(c\). Their \((p-1)\)-st powers therefore
differ, forcing \(h=0\) and \(z=x\). These lines all have unique
row vectors. A vector with all slopes equal satisfies
\(x_i-x_1\in\mathbb F_p\) in every coordinate. Its line has direction
\((1,\ldots,1)\) and is determined exactly by the \(r-1\) differences.
There are \(p^{r-1}\) such lines, each with \(q\) row vectors. Thus
the total number of lines is \(q^r-(q-1)p^{r-1}\).

Two different points determine the line. Each line gives exactly
\(q^k-q\) nonconstant column lists. All \(q^r\) constant lists occur
because \(f(x,0)=x\). Therefore
\[
\boxed{|\operatorname{im}T_f|=q^r+
          \bigl(q^r-(q-1)p^{r-1}\bigr)(q^k-q).}
\]
An ordered list containing two distinct columns on any line with two unequal
row slopes can be decoded using those rows. Once two distinct column
inputs are recovered, every other row's slope follows from its output
difference and its intercept follows by subtraction. The intercept is
the original row input \(x_i\), including when two slopes coincide.
Any different preimage would be another row vector on the same line.

## Consequences and limits

For the original four terms, the construction has deficit
\((p+1)q^3-(2p+1)q^2+pq\). In characteristic two, the upper bound on the
optimal deficit improves from \(4q^3+O(q^2)\) for the reciprocal family
to \(3q^3+O(q^2)\). The general obstruction still gives
\(2q^3-O(q^2)\). For equal sides of length \(r\), the leading
construction constant is \(1+p^{r-1}\) at fixed characteristic.
The order-32 square check gives 955,328 images versus 926,560 for the
reciprocal table. The order-25 and prime-field cases retain their losses.
[Reciprocal control and universal obstruction](MANUSCRIPT.md#universal-obstruction-and-the-density-law)

As \(q=p^d\to\infty\) at fixed \(p\), the original square also has almost all inputs in
singleton fibers. A nonconstant output has either a unique preimage or
one of the \(p\) exceptional lines' \(q\) preimages. For repeated output
columns, nonzero row slopes force the input columns to repeat. For a
fixed input column and an observed symbol, the row input solves a
nonzero polynomial of degree at most \(p\), so there are at most \(p\)
choices. Thus all fibers have size at most \(p^2q\), and at most
\(q^2+p(q^2-q)\) fibers have size greater than one. These statements
recover the optimal normalized Rényi rates along each fixed
characteristic by the same moment argument as the modified reciprocal
table. The earlier all-alphabet result has a different extension step.
[Existing entropy argument and prior rates](MANUSCRIPT.md#2-joint-recovery-and-entropy-for-the-four-term-relay)

The relevance is to encoders constrained to run identical local code.
The proof uses exactly one table, no position-specific code, and a
receiver operating on the original ordered outputs. It concerns
noiseless recoverability and image sizes. The unrestricted optimal leading coefficient and scientific priority
remain open.

## Replay and publication status

An affine-line and decoder check and a literal independent arithmetic
evaluator agree on all 12 square cases. The rectangular audit compares
canonical line counts to exhaustive original tuples on nine additional
cases. Additional equivalence between different field representations
is tested in the square check through different irreducible
polynomials wherever available. The Lean artifact states the full
count in the original problem over finite fields. It elaborates with
warnings as errors under Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. A clean build and separate kernel replay verified the full count. The
checked theorem is `TraceShiftRelay.statement_proof` and depends only on
`propext`, `Classical.choice`, and `Quot.sound`. The formal source
generated the claim text below.
[Square receipts](reproduction/trace-shift/evidence.json) · [Rectangular receipts](reproduction/trace-shift/rectangular-evidence.json) · [Lean statement](reproduction/trace-shift/TraceShiftSpec.lean) · [Generated claim](reproduction/trace-shift/CLAIM.txt) · [Replay](reproduction/trace-shift/replay.log)

Run from `reproduction/trace-shift` using Python 3.11 or newer.

```sh
python3 -B verify.py | diff -u evidence.json -
python3 -B rectangular.py | diff -u rectangular-evidence.json -
```

To rebuild the proof and reproduce the generated claim, run
`bash replay_lean.sh /path/to/built/mathlib /path/to/lean-4.36.0/bin`
from the same directory.
