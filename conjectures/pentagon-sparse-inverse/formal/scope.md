# Sparse inverse bins at the pentagon

This is a statement-only artifact for assignment 28. The Lean declaration defines a proposition and does not provide its proof or finalize admission. The numerical deductions below specialize the reviewed paper argument to the requested finite bound. [Assignment](../control/assignment-28.md) · [Reviewed argument](../control/sparse-inverse-bin-obstruction.md)

## Literal scope

The source is an arbitrary finset \(D\subseteq(\mathbb Z/5)^n\). A pair distinguishes when some source-coordinate difference has cyclic distance at least two. The bin map \(b:D\to(\mathbb Z/5)^m\) is arbitrary and injective. Its real representatives are \((b(x)_j).\mathrm{val}/5+\operatorname{offset}(x,j)\), with \(0\le\operatorname{offset}(x,j)<1/5\). Thus the representative lies in the original half-open bin. For each native distinguishable pair, some actual output coordinate must have absolute representative difference in \((2/5,1-2/5)\), exactly strict circular distance above \(2/5\). The offsets can depend on the entire source word.

For each source coordinate \(i\), the declaration requires one fixed \(J_i\subseteq\mathrm{Fin}(m)\) of size at most \(K\). Equality of two retained words' bins on \(J_i\) implies equality of their source \(i\)-labels. Equivalently their \(i\)-labels factor through the restriction of the bin word to \(J_i\). On each occurring assignment use its uniquely determined label, and on assignments outside that image choose any label. No adjacency condition is imposed on this extension and the dependency sets may overlap.

## Finite constants

Let \(L=10^6(K+1)^2 10^K\), \(K\ge1\). The target natural inequality is
\[
 |D|^L 2^n\le 5^{Ln}\qquad\text{when } Lm\le(L+1)n .
\]
If \(D\) is empty, its \(L\)-th power is zero since \(L>0\). If \(n=0\), the source word type has one element, so \(|D|\le1\) and the bound holds directly. For the remaining case suppose the inequality fails. Then \(n>0\) and \(\log(5^n/|D|)< n\log2/L\). Injectivity gives \(B=\log(5^m/|D|)\ge0\), and the width inequality yields
\[
B=(m-n)\log5+\log(5^n/|D|)
  \le (\log5+\log2)n/L \le 4n/L.
\]
Here \(\log5\le9/4\) follows, for example, from the first three terms of the exponential series, and \(\log2\le1\).

Choose \(d=100(K+1)\). There are at most \(h\le Kn/d\le n/100\) output bins used in more than \(d\) of the selected dependency sets. Fix their values on a fiber of size at least \(|D|5^{-h}\), then delete these output coordinates. Their actual positions cannot distinguish inside the shared bins, and the remaining map is still injective on the retained \(D'\). Put \(m'=m-h\). The new bin defect is at most \(B\).

Each remaining output bin occurs in at most \(d\) dependency sets. In the paper's disjoint-window argument, a greedy selection of \(r\) disjoint bad rules covers at most \(Kd r\) bad rules. Each selected rule independently lowers the averaged product-window occupancy by a factor at most \(1-10^{-K}\). Counting each bin word in \(2^{m'}\) windows gives \(r[-\log(1-10^{-K})]\le B\). Hence the number \(g_{\mathrm{bad}}\) of bad rules satisfies
\[
g_{\mathrm{bad}}\le Kd\,10^K B
 \le \frac{400K}{10^6(K+1)}n\le n/1000.
\]
The slice defect is bounded by
\[
\log(5^n/|D'|)\le n\log2/L+h\log5
 \le (1/L+9/400)n\le n/40,
\]
using \(L\ge400\).

Of the good scalar rules, let \(s\) be signed projections and \(k\) the number of distinct bins used by those projections. The scalar classification gives at most three source labels for each other good rule. Thus \(|D'|\le 5^{k+g_{\mathrm{bad}}}3^{n-s-g_{\mathrm{bad}}}\). Because \(k\le s\), the source defect is at least
\[
(s-k)\log5+(n-s-g_{\mathrm{bad}})\log(5/3)
 \ge (n-k-g_{\mathrm{bad}})\log(5/3).
\]
The integral lower bound \(\log(5/3)\ge2/5\) gives \(n-k\le n/16+n/1000<n/10\), so in particular \(k\ge9n/10\).

Choose one source projection for each of the \(k\) bins. The matched-window dilation bound from the paper gives \(|D'|/5^n\le(5/2)^{m'-k}(4/5)^k\). Therefore, using \(\log(5/4)\ge1/5\) by integration and \(\log(5/2)\le3/2\),
\[
\begin{aligned}
\log(5^n/|D'|)&\ge k/5-\tfrac32(m'-k)\\
 &\ge (3/100-3/(2L))n>n/40 .
\end{aligned}
\]
Here \(m'-k\le n/10+n/L\), and the last inequality uses \(L>300\) and \(n>0\). This contradicts the slice defect bound. The logarithms are only used in this scope calculation, while the proposed Lean proposition is a natural-number inequality with the original real positions.
