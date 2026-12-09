# Arbitrary-domain affine bin specification

This is a statement-only review artifact for assignments 23 and 24. The Lean file declares the target propositions and prints their elaborated types and bodies. It supplies no theorem inhabitant, proof implementation, or admission decision. The arithmetic below records how the constants in the propositions follow from the supplied paper estimates. [Paper derivation](../control/arbitrary-domain-affine-bins.md) · [Earlier literal semantics](../control/PrimeAffineSpec.lean)

## Literal scope

The parameters are a prime \(p\), an integer \(q\ge2\) with \(2q<p\), and natural widths \(n,m\). The source domain is an arbitrary finset \(D\) of functions \(\mathrm{Fin}(n)\to\mathbb Z/p\), including the empty set. A pair is distinguishable when some modular difference \(u=y_i-x_i\) has \(\min(u.\mathrm{val},p-u.\mathrm{val})\ge q\). The bins are the ambient affine map \(b+Lx\). For a bin label \(j\) the actual real representative is \(j.\mathrm{val}/p+\mathrm{offset}(x,i)\), with \(0\le\mathrm{offset}(x,i)<1/p\). The offset sees the entire retained word. For representatives in \([0,1)\), the inequalities \(q/p<|s-t|<1-q/p\) are exactly strict circular separation above \(q/p\). Every native distinguishable pair needs one such witness. The rectangular proposition assumes no rank or injectivity constraint. The square proposition additionally requires an ambient linear equivalence, with no affine-space condition on the retained domain.

## Square arithmetic

Let \(d=|D|/p^n\) and \(K=160p^3\). For empty \(D\) the natural inequality is immediate. For the other domains the paper's two estimates, with its integer disjoint-minor parameter \(k\), are

\[
d\le \rho_q^k,\qquad
d\le \left(\frac{p-1}{p}\right)^n
          \left(\frac{p^3}{q(p-1)}\right)^{3k},
\qquad
\rho_q^2=\frac{2q^2+1}{3q^2}.
\]

For \(q\ge2\), \(\rho_q^2\le3/4<49/64\). Bernoulli's inequality gives \((8/7)^{8p}\ge 1+8p/7\ge p\). If \(20p^2 k\ge n\), then \(K=8p\cdot20p^2\) gives
\[
d^K\le ((7/8)^{8p})^{20p^2k}\le p^{-20p^2k}\le p^{-n}.
\]
If \(20p^2k<n\), use \(q(p-1)\ge1\) in the second estimate. Bernoulli gives \((p/(p-1))^p\ge1+p/(p-1)>2\). Together with \(p\le2^p\), this yields
\[
d^{2p}\le 2^{-2n}p^{18kp}\le 2^{18kp^2-2n}\le 2^{-n}.
\]
Raising to \(80p^2\ge p\) yields \(d^K\le 2^{-80p^2n}\le p^{-n}\). Clearing the positive denominator gives exactly \(|D|^K p^n\le p^{Kn}\).

## Rectangular arithmetic

Let \(r=\operatorname{rank}L\). As in the paper, the bin-fiber estimate gives \(d\le(q/p)^{n-r}\): each fiber is a source clique, and projecting to \(n-r\) information coordinates of the kernel translate bounds its size by \(q^{n-r}\). There are at most \(p^r\) bins. The second restriction retains a fraction at least \((q/p)^{m-r}\) by confining the unselected original outputs to windows. The remaining \(r\) actual outputs still preserve every distinction on the restricted domain. Complete their independent bin forms to a basis, retain their actual positions, and add positions within the new bins to obtain the invertible square chart. Applying the square bound to its density gives \([d(q/p)^{m-r}]^K\le p^{-n}\). Multiply this by the \(K\)-th power of the fiber estimate to get
\[
d^{2K}p^n(q/p)^{Km}\le(q/p)^{Kn}.
\]
Clearing denominators yields the stated natural inequality
\[
|D|^{2K}p^n q^{Km}\le p^{K(n+m)}q^{Kn}.
\]
This orientation avoids subtraction of natural exponents and uses \(r\le\min(n,m)\) in the two component bounds. Equivalently the density constraint is \(d^{2K}\le p^{-n}(p/q)^{K(m-n)}\) using signed exponents in the positive rationals. Extra outputs weaken it and fewer outputs strengthen it. At \(m=n\), the \(q\)-powers cancel and the rectangular statement gives \(d^{2K}\le p^{-n}\) for all square linear parts. The invertible statement gives the stronger \(d^K\le p^{-n}\).
