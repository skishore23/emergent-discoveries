# Arbitrary-domain affine post-build review

**Publication decision.** The two unconditional Lean theorems are ready to cite as formal verification of the exact pinned \(K=160p^3\) inequalities. The paper's stronger logarithmic exponent should be labeled as a paper result. The original native strict chart and admissible parameter range agree in both sources. [Generated claims](CLAIM.txt) · [Original statement](../README.md)

## Original chart and checked statement

The natural parameters with \(p\) prime, \(2\le q\), and \(2q<p\) are exactly the prime and integer threshold range in the paper. The native words are functions \(\operatorname{Fin}(n)\to\mathbb Z/p\mathbb Z\). For \(u=y_i-x_i\), the canonical representative is in \([0,p-1]\), so \(\min(u.\mathrm{val},p-u.\mathrm{val})\) computes cyclic distance. Source separation includes equality at \(q\). The subtype of the finset \(D\) represents every subset of the finite source, with its true cardinality and all its native distinctions inherited coordinatewise.

For each word and output coordinate the bin is the corresponding residue of \(b+Lx\). The representative in the output circle is \(j/p+\varepsilon\), with \(\varepsilon\in[0,1/p)\) allowed to depend arbitrarily on the word and coordinate. This is a bijective parametrization of all possible locations within the prescribed half-open bin. For two representatives in \([0,1)\) at absolute difference \(t\), their circle distance exceeds \(q/p\) precisely when \(q/p<t<1-q/p\). Thus the universal preservation clause has precisely the right direction, pair domain, witness coordinate and strict endpoints.

The square statement is for ambient linear equivalences at equal widths. The rectangular statement quantifies every \(n,m\) and every ambient linear map and covers singular equal-width maps as well. It permits \(D=\varnothing\), zero rank and zero widths. With \(n=0\) there is at most one source word. With \(m=0\) the witness requirement makes \(D\) a native clique. The bins, offsets and quantifiers continue to encode those cases directly. [Pinned specification](ArbitraryAffineSpec.lean)

## Proof entry points and replay gates

The final source declares \(\texttt{square_bound : squareStatement}\) and \(\texttt{rectangular_bound : rectangularStatement}\) exactly as in the generated claims. Both supply the proven \(\texttt{matrix_data}\) to the intermediate reductions. That construction invokes \(\texttt{invertible_dichotomy}\) on the matrix of the given equivalence, converts the two disjoint minors and the sparse-plus-low-rank decomposition to the data expected by the square proof, and discharges the correction rank inequalities. The square reduction uses the two-minor window estimate and matched correction estimate before the \(K\) arithmetic. The rectangular reduction uses rank and nullity, a clique bound on each fiber, and completion of selected independent original output forms after window restriction. It preserves the selected actual positions, applies the square bound on the restricted domain, and clears the window denominators in natural-number arithmetic. This chain discharges the intermediate matrix and square hypotheses internally and introduces no additional hypothesis on the original chart. [Final proof](ArbitraryAffineProof.lean) · [Square reduction](ArbitraryAffineConditional.lean) · [Matrix dichotomy](MaximalMinors.lean) · [Rectangular reduction](ArbitraryAffineRectangular.lean)

- **Pin and claim fidelity.** The post-build spec is byte-identical to the admitted source, SHA-256 \(\texttt{f97230646cb46289f91e7811f92fa31715eb7b8e428ba146d1e5960ecaa0f964}\). The three pinned files match the manifest. The post-build scope review agrees byte-for-byte with the original review. The full pinned print transcript appears in the independent-build log, and each definition in the generated claims agrees with its logged counterpart. Both theorem signatures are directly present in the final source. [Pin manifest](SHA256SUMS) · [Pinned print](print.txt) · [Scope review](SCOPE-REVIEW.md)
- **Independent build and kernel checking.** The supplied log identifies Lean 4.36.0 and Mathlib commit \(\texttt{fc4f59e577feb1a4956671bc04ac18aaaf8cd842}\). It records 18 distinct module passes through the final proof. Those modules match the exported proof sources, and all 22 local import edges among the 18 point to earlier passes. The extra \(\texttt{ArbitraryAffineReplay.lean}\) is a diagnostic import and print file outside the final proof's dependency chain. The log records generation of the claims from the rebuilt proofs after the successful checks. [Full replay](FULL-REPLAY.log) · [Diagnostic source](ArbitraryAffineReplay.lean)
- **Axioms and completion.** The ten axiom reports, including both final theorems, give exactly \(\texttt{propext}\), \(\texttt{Classical.choice}\), and \(\texttt{Quot.sound}\). The theorem allowlist passed. The receipt for \(\texttt{emergent-seven-hour-20261209-arbitrary-kernel-01}\) records \(\texttt{COMPLETED}\), worker exit 0, worker and guardian reaped, and no remaining owned processes. This review validated the supplied clean-build and kernel-check evidence against the exported source and claims. It did not launch another Lean build or independently reconstruct the receipt fingerprint. [Full replay](FULL-REPLAY.log) · [Kernel receipt](FULL-REPLAY.log)

## Comparison with the logarithmic paper bound

Set \(d=|D|/p^n\) and \(K=160p^3\). Dividing the square inequality by positive powers of \(p\) gives \(d^K\le p^{-n}\). Dividing the rectangular inequality gives \(d^{2K}p^n(q/p)^{Km}\le(q/p)^{Kn}\). Taking the respective nonnegative roots, valid also at \(d=0\), the formal density bounds are
\[
d\le e^{-(\log p)n/K},\qquad
d\le e^{-(\log p)n/(2K)+(m-n)\log(p/q)/2}.
\]
The paper has these same width terms and uses the stronger rate
\(\gamma=a b_0/(b_0+A)\), where \(a=\log(p/(p-1))\), \(b_0=-\log\sqrt{(2q^2+1)/(3q^2)}\), and \(A=3\log(p^3/[q(p-1)])\). In the admissible range \(a\ge1/p\), the square root is at most \(\sqrt{3/4}<7/8\), and \(b_0\ge 1/8\). Also \(0<A\le9\log p\). Thus
\[
\gamma\ge\frac1{p(1+72\log p)}>\frac{\log p}{160p^3},
\]
where \(\log p+72(\log p)^2\le p+72p^2<160p^2\). The paper therefore implies the exact checked inequalities and has a strictly smaller upper-bound expression for positive \(n\). The bounds agree at \(n=0\). Publication can state the sharper paper estimate alongside the two kernel-checked inequalities with their explicit constant and corresponding scopes. [Paper bound](../README.md) · [Checked claims](CLAIM.txt)
