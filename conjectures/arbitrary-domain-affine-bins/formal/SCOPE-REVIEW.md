# Arbitrary-domain affine specification review

**Decision.** Pin the exact reviewed bytes for implementation. The paper estimates imply both literal natural-number inequalities with \(K=160p^3\) throughout the guarded scope.

All three SHA-256 digests match the supplied manifest.

| File | SHA-256 |
|---|---|
| ArbitraryAffineSpec.lean | f97230646cb46289f91e7811f92fa31715eb7b8e428ba146d1e5960ecaa0f964 |
| print.txt | ecc7b0182a8d5571b33e1ddc77fbbc71735d739c31c889a63d0f033a5f2d8355 |
| scope.md | fd45ddfb1d5c134e41b17ba89ab4f1091dc6b2ea5ff4e6f8dd4765d4ea26a06f |

## Literal statements

The source and supplied transcript agree. The two targets are proposition definitions, with proofs left to implementation. For natural parameters under the prime instance and guards \(2\le q\) and \(2q<p\), they assert the following under the corresponding preservation hypothesis.

- **ArbitraryAffine.squareStatement** uses equal widths \(n\) and an ambient linear equivalence, coerced in the print to its underlying linear map. Its conclusion is \(|D|^Kp^n\le p^{Kn}\).
- **ArbitraryAffine.rectangularStatement** uses arbitrary widths \(n,m\) and any ambient linear map. Its conclusion is \(|D|^{2K}p^nq^{Km}\le p^{K(n+m)}q^{Kn}\).

The guarded natural thresholds cover every integer threshold of the paper and imply \(p\ge5\). The finset subtype ranges over precisely the retained words, including the empty domain. The modular difference \(u=y_i-x_i\) is in \(\mathbb Z/p\), with canonical value below \(p\). Thus natural subtraction in \(\min(u.\mathrm{val},p-u.\mathrm{val})\) computes the cyclic distance, and the native threshold is inclusive. The affine bin is \(b+Lx\). Real division of the canonical bin value by \(p\) and the offset bounds give exactly the assigned half-open bin, with the offset allowed to depend on the whole retained word. For the absolute difference \(t\) of two representatives, circular distance is \(\min(t,1-t)\), so the printed conditions \(q/p<t<1-q/p\) express precisely strict circular separation above \(q/p\). Every native distinguishable pair requires a witness.

## Square arithmetic

Write \(d=|D|/p^n\). The paper gives a nonnegative integer \(k\) with \(d\le\rho_q^k\) and \(d\le ((p-1)/p)^n (p^3/[q(p-1)])^{3k}\). Since \(\rho_q^2=(2q^2+1)/(3q^2)\le 3/4<49/64\), the first estimate gives \(d\le(7/8)^k\), including \(k=0\).

If \(n\le20p^2k\), Bernoulli gives \((8/7)^{8p}\ge 1+8p/7\ge p\). As \(K=(8p)(20p^2)\),
\[
d^K\le ((7/8)^{8p})^{20p^2k}\le p^{-20p^2k}\le p^{-n}.
\]
This includes equality at the cutoff. If \(20p^2k<n\), use \(q(p-1)\ge1\), Bernoulli's \((p/(p-1))^p\ge1+p/(p-1)>2\), and \(p\le 2^p\). Then
\[
d^{2p}\le 2^{-2n}p^{18kp}\le 2^{-2n+18kp^2}\le 2^{-n},
\]
using \(18kp^2\le n\). The intermediate exponents on positive bases here are signed. Raising to \(80p^2\ge p\) gives \(d^K\le2^{-80p^2n}\le 2^{-pn}\le p^{-n}\). Substituting \(d\) and multiplying by \(p^{Kn+n}\) gives exactly the printed square inequality.

## Rectangular arithmetic

Set \(a=q/p\) and \(r=\operatorname{rank}L\le\min(n,m)\). A bin fiber is a native clique since equal bins confine each actual output pair to distance below \(1/p\). Its kernel translate has an injective projection to \(n-r\) information coordinates, each with at most \(q\) clique labels. At most \(p^r\) occupied bins therefore give \(d\le a^{n-r}\).

Keep \(r\) independent original bin forms and average over cyclic windows of \(q\) bins in the other \(m-r\) outputs. A choice retains density \(d'\ge d a^{m-r}\) in the same source universe. The constrained output arcs cannot witness strict separation, so the selected actual outputs preserve every distinction on the restriction. Complete their forms to a basis of the source dual, with zero offsets on the added outputs, to apply the invertible square bound. This gives \((d a^{m-r})^K\le (d')^K\le p^{-n}\).

Multiply this inequality by the powered fiber bound and then multiply by \(p^na^{Kr}\). Using \(r\le n,m\) yields
\[
d^{2K}p^n a^{Km}\le a^{Kn}.
\]
Substitute \(d\) and \(a\), then multiply by \(p^{2Kn+Km}\). The right side becomes \(p^{Kn+Km}q^{Kn}=p^{K(n+m)}q^{Kn}\), and the left side becomes \(|D|^{2K}p^nq^{Km}\).

Both denominator clearings multiply by strictly positive factors and are reversible. The natural-to-real cast preserves products and natural powers and reflects order. The resulting natural inequalities use the printed exponents exactly, with no rounding or strengthening.

## Zero cases

- Empty \(D\) makes both left sides zero because \(K,2K>0\).
- At \(n=0\) there is one possible source word and no native distinguishing coordinate. The square conclusion is \(|D|^K\le1\). The rectangular conclusion is \(|D|^{2K}q^{Km}\le p^{Km}\), from \(|D|\le1\) and \(q<p\).
- At \(m=0\) the witness coordinate is impossible, so the domain is a clique and \(|D|\le q^n\). Since \(K\ge p\), \((q/p)^K\le 2^{-K}\le1/p\). Hence \(|D|^{2K}p^n\le q^{2Kn}p^n\le p^{Kn}q^{Kn}\), the exact rectangular conclusion. This includes \(n=m=0\). The general argument also permits rank zero and uses the singleton empty product when there are no windows to choose.

Verification used checksum checks, comparison with the supplied print transcript, and the paper's previously reviewed estimates.
