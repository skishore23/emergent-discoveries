# Prime affine statement admission

Admit both propositions in [PrimeAffineSpec.lean](PrimeAffineSpec.lean) for theorem implementation at the pin below. This is an independent mathematical and source review. The elaboration evidence is the supplied transcript. [Prime-boundary proof](../proof.md) · [Replay transcript](PrimeAffineSpec.print.txt)

## Literal scope and matrix reduction

The prime instance supplies the field \(\mathbb F_p\). The coordinate basis of \(\operatorname{Fin}(n)\to\mathbb F_p\) gives dimension \(n\), and \(V\) is finite-dimensional with \(d=\operatorname{finrank}V\). The domain subtype is exactly \(x_0+V\), of size \(p^d\). For \(s=(y_i-x_i).\mathrm{val}\), the circle distance between native labels is \(\min(s,p-s)/p\). The existential test is therefore the native fraction graph's word distinction, including equality at \(q/p\).

The bin assignment \(b+L(x-x_0)\) represents any affine bin map on that domain. The offset guard puts each representative in its bin \([b_i/p,(b_i+1)/p)\subset[0,1)\) and permits arbitrary dependence on the full domain point and output index. For absolute representative difference \(h\), the circle distance is \(\min(h,1-h)\), so the open interval in preservation is exactly strict circle separation above \(q/p\). Preservation runs from native distinction to output distinction.

Let \(D=\{-(q-1),\ldots,q-1\}\) in the field. A directed bin difference \(s\in[-q,q]\) gives displacement \(s/p+\delta\bmod 1\), where the offset difference satisfies \(|\delta|<1/p\). If \(s\in D\), separation is impossible. At \(s=q\) it occurs exactly when \(\delta>0\), because the displacement is positive and strictly below \((q+1)/p\le1-q/p\). Reversal gives the decreasing rule for \(-q\). The strict offset bound handles \(p=2q+1\) as well.

A nonzero kernel direction of \(L\) could be scaled to have native entry \(q\). The pair from \(x_0\) to that translate would distinguish natively but agree in all bins. Hence \(L\) is injective, \(W=L(V)\) has dimension \(d\le m\), and a quotient identification gives \(A\) with kernel \(W\) and codomain width \(r=m-d\). Extend \(S=L^{-1}\colon W\to V\subseteq\mathbb F_p^n\) to a linear map \(\Lambda\) by completing a basis. The stack \((A,\Lambda)\) has trivial kernel.

The threshold predicate is precisely membership in \(D\cup\{\pm q\}\) coordinatewise, with at most one exception to \(D\). For such a \(w\in W\), suppose \(S(w)\notin D^n\). Every step of the closed walk \(x_0+tS(w)\), with \(t\) running by unit increments around \(\mathbb F_p\), lies on the actual domain and distinguishes natively with bin difference \(w\). With no exception no step can separate. With one, its offset must increase strictly at every step for \(+q\), or decrease strictly for \(-q\), including the return step. This proves the matrix image hypothesis.

## Matrix bound and quantitative gain

The matrix proposition allows a dependent check matrix. Syndrome sets have size at most \(p^r\) regardless of rank. In each of \(q\) rounds greedily add unused column positions while the binary subset sum set grows by a factor greater than \(3/2\). The disjoint selected sets \(T_j\) each have size at most \(r\log_{3/2}p\). For every final remainder index \(i\in R\), translation by \(Ae_i\) overlaps each round's syndrome set on at least half its points, by the termination rule and the union formula.

Use the kernel relations ternary on \(T_j\) and zero elsewhere except for an optional single \(+1\) on \(R\). If a row of \(\Lambda\) had a nonzero witness from every family, all ternary sums of the \(q\) witnesses would obey the threshold predicate. The \(T_j\) are disjoint, and attaining \(\pm q\) on \(R\) uses all witnesses at that one position. The interval \([-q,q]\) embeds in the field. Yet Cauchy–Davenport on the \(q\) three-element row-value sets gives at least \(\min(p,2q+1)=2q+1\) values, impossible within \(D\). Assign each row to a family it annihilates, giving blocks \(\Lambda_j\).

The lift \((Au,\Lambda_j u)\) of binary vectors supported on \(T_j\) has one point per syndrome because differences of representatives belong to the family. For syndromes \(s,s+Ae_i\) with representatives \(u,v\), the relation \(u+e_i-v\) shows the lift overlaps its translation by \((Ae_i,\Lambda_j e_i)\) on at least half its points. For a nonzero direction, a proper line fiber of size \(k\) contributes at most \(k-1\) overlap points since the direction generates the line. Its conditional entropy for the uniform lifted point is \(\log k\ge2(1-1/k)\log 2\). This inequality holds with equality at \(k=1,2\) and follows from \(\log k\ge2\log 2\) at \(k\ge4\), with \(k=3\) following from \(3^3>2^4\). A full fiber contributes entropy \(\log p\ge2\log 2\). Each half-overlap direction therefore gives conditional entropy at least \(\log 2\). Choose independent directions in a common basis. The sum of the corresponding coordinate entropies given all other coordinates is at most the full entropy, by the chain rule and conditioning. Thus each block's stacked columns on \(R\) have rank at most \(r\log_2 p\). Injectivity of the full stack gives \(|R|\le qr\log_2 p\). Adding the selected positions gives the paper coefficient \(C_0=q(\log_{3/2}p+\log_2p)\).

Bernoulli's inequality gives \((3/2)^{2p}\ge1+p>p\) and \(2^p\ge1+p>p\). Hence \(C_0<3pq<4pq\). With \(C=4pq\) and \(d\le m\), the natural-number inequality \(m+Cd\le Cm\) is exactly \(m\le C(m-d)\). The bound forces redundancy at least \(m/C\), including \(m=0\) when \(d=m\). At fixed \(p,q\) and \(m=n+o(n)\), native density is at most \(p^{-n/C+o(n)}\). If \(d=n-o(n)\), the bound gives \(m\ge C(n-o(n))/(C-1)\). These gains apply to the guarded affine chart class.

## SHA-256 pins

The source hash matches the declared pin. The remaining hashes identify the companions as inspected. [Scope record](SCOPE.md)

| File | SHA-256 |
|---|---|
| PrimeAffineSpec.lean | eb7bfe780a34fd2cb24e8783e8e818103177a464e121c85c425f345bbbc08b98 |
| PrimeAffineSpec.print.txt | 2e224bc63d81b69f046cdea5ee0b6f2ffb57f0823603bceb24062e607e0ea9a3 |
| ScopeReplay.lean | f2592e84b073c5ab282e97e209cc9e61e00a559051bb2aad19a668ff7571c367 |
| scope.md | 78bffd9d9f91de8cfec3592567d04d9bc27e21e1d198b1cf1f9050de32db972b |
