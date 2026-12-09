# Sparse inverse bins at the pentagon

**Admitted for formal implementation as pinned.** The exact proposition matches the all-coordinates-tracked pentagon case of the reviewed obstruction. The explicit width band and density bound follow with the stated constant. No correction is required. [Lean source](SparseInverseSpec.lean) · [Printed declarations](print.txt) · [Scope](scope.md)

Recomputed all three SHA-256 digests with OpenSSL and matched each to the manifest. Compared the supplied Lean printout with the source from `Word` through `statement`, including the types, hypothesis order, strict inequalities and exponents. The pin defines a proposition and prints its definition. This review used the supplied transcript without replaying the Lean imports. [Manifest](SHA256SUMS)

## Literal semantics

The source is an arbitrary finset of functions \(\mathrm{Fin}(n)\to\mathbb Z/5\), and the map \(b\) takes its subtype of retained words to bin words. The residue value lies in \(0,\ldots,4\), so the natural subtraction in \(\min(a.\mathrm{val},5-a.\mathrm{val})\) gives the cyclic distance. A pair distinguishes exactly when some coordinate difference is \(2\) or \(3\) modulo \(5\).

A bin with residue value \(r\) and offset in \([0,1/5)\) gives a real position in \([r/5,(r+1)/5)\). Every real position in that bin has this representation by subtracting \(r/5\). The offset may depend on the entire retained word and the output index. For absolute position difference \(t\) the circular distance is \(\min(t,1-t)\), since \(0\le t<1\). The printed existential requires both \(2/5<t\) and \(t<3/5\) at the same coordinate. Two positions in a shared bin or in a shared adjacent two-bin window, including the window across \(4,0\), lie on an arc of length at most \(2/5\). Such a coordinate cannot witness a strict distinction.

For each source coordinate \(i\), one fixed set \(J_i\) of at most \(K\) output bins works for every pair. On each restriction of a bin word that occurs in the image, the equality implication gives a unique source \(i\)-label. Assign any label to each unused restriction to obtain a total decoder. Conversely, evaluation by such a decoder gives the equality implication. Empty sets give constant decoders, with the empty-domain case vacuous. Supports may overlap arbitrarily and their extensions need satisfy no adjacency condition. Local determination for every \(i\) itself implies injectivity by coordinatewise equality, so the explicit injectivity premise agrees with the paper without further restricting this case.

## Natural inequality and zero widths

The printed formula has \(K,n,m:\mathbb N\), \(K\ge1\), \(L=1000000(K+1)^2 10^K\) and width premise \(Lm\le(L+1)n\). The target is exactly \(|D|^L 2^n\le 5^{Ln}\), using natural powers and products. In real arithmetic the width premise gives \(m\le n+n/L\) and allows widths below \(n\). For nonempty \(D\) the goal is equivalent to \(\log(5^n/|D|)\ge n\log2/L\).

- For empty \(D\), the left side is zero because \(L\ge40{,}000{,}000>0\).
- For \(n=0\), the width premise forces \(m=0\). There is one empty source word, hence \(|D|\le1\), and both width-dependent powers equal one.
- For \(m=0<n\), injectivity into the singleton empty-output word type gives \(|D|\le1\). The bound follows from \(|D|^L2^n\le2^n\le5^n\le5^{Ln}\).

## Independent finite calculation

Suppose the goal fails with \(D\ne\varnothing\) and \(n>0\). Let \(E=\log(5^n/|D|)<n\log2/L\). Injectivity and the width premise give \(0\le B=\log(5^m/|D|)=E+(m-n)\log5\le4n/L\). Here \(\log2\le1\) and \(\log5\le9/4\), the latter from \(1+9/4+(9/4)^2/2>5\).

Use degree cutoff \(d=100(K+1)\). Since total incidence is at most \(Kn\), there are \(h\le Kn/d\le n/100\) bins of degree above \(d\). A largest common assignment slice has \(|D'|\ge |D|5^{-h}\). Deleting the fixed bins preserves injectivity and strictness by the shared-bin observation. With \(m'=m-h\), the bin defect is at most \(B\), and the source defect satisfies
\[
 E'=\log(5^n/|D'|)\le(1/L+9/400)n\le n/40 .
\]

Substitute the fixed bin labels in the local decoders. A bad rule has nonempty support and a pair of adjacent-or-equal assignments with distinguishing labels. A greedy family of \(r\) disjoint bad supports covers at most \(Kd r\) bad rules, since each support has size at most \(K\) and each surviving bin has degree at most \(d\). A selected support of size \(j\) loses at least one of its \(2^j\) patterns in its designated adjacent window, which occurs with probability \(5^{-j}\). Both patterns occurring would produce a native distinction with every output confined to a common window. Disjointness gives independent window factors and each bin word occurs in \(2^{m'}\) windows. Therefore \(r[-\log(1-10^{-K})]\le B\). Since \(-\log(1-x)\ge x\), the bad count \(g\) satisfies
\[
 g\le Kd\,10^K B\le \frac{400K}{10^6(K+1)}n\le n/1000 .
\]

The good scalar rules satisfy the reviewed classification on their full local products. Nonzero line winding forces a signed projection and propagates across parallel lines. In the zero-winding case the integer lift changes by at most one along strong product edges, so the diameter two bounds the label count by three. Empty supports are constant. If \(s\) signed projections use \(k\) distinct bins, their labels jointly take at most \(5^k\) values. The bad rules contribute at most \(5^g\) and the other good rules at most \(3^{n-s-g}\). Since \(s\ge k\) and \(\log(5/3)\ge2/5\) by integration,
\[
 E'\ge(s-k)\log5+(n-s-g)\log(5/3)
    \ge\tfrac25(n-k-g).
\]
Hence \(n-k\le n/16+n/1000<n/10\).

Choose one projection per used bin. Fixing unmatched source letters and confining unmatched outputs to adjacent windows retains at least \(5^{-(n-k)}(2/5)^{m'-k}\) of \(D'\). In the reviewed successive dilation, each varying matched alphabet at fixed other records is proper. A full alphabet would yield a strict one-output chart of the pentagon. An arc of length slightly above \(2/5\) and below the least required witness distance could then contain at most two letters, but its mean occupancy over arc starts would exceed two. Each nonempty proper set of \(j\) bins meets at least \(j+1\) windows and grows by a factor of at least \(5/4\). At most \(5^k\) final records give at most \(4^k\) retained words after fixation and confinement. Rearranging yields \(|D'|/5^n\le(5/2)^{m'-k}(4/5)^k\).

Now \(0\le m'-k\le n/10+n/L\). Integration gives \(\log(5/4)\ge1/5\) and \(\log(5/2)\le3/2\), so
\[
 E'\ge k/5-\tfrac32(m'-k)
     \ge (3/100-3/(2L))n>n/40 .
\]
The last step uses \(L>300\) and \(n>0\). This contradicts the upper bound on \(E'\). The argument excludes strict failure of the exact natural inequality, so the weak conclusion in the pin is valid.
