# Conjecture: Storage bounds on antipodal folded odd cubes

This is a mathematical proof draft for a dimension-uniform bound. The one-cross lemma and the individual bounds for dimensions seven and nine are the scoped Lean claims. The all-dimension combinatorial specialization described here awaits its own Lean proof. The exact replay checks dimensions 5 through 17. [Lean study](../../studies/recovery-entropy-certificates/README.md)

For $k\ge 2$, put $n=2^{2k}$, and write $2s$ for an even integer nearest $k$. The proposed bound for the antipodal folded $(2k+1)$-cube is

$$
h(V)\ \le\ \frac n2+\frac12\binom{2s}{s}\binom{2k-2s}{k-s}.
$$

This is $n/2+(1+o(1))n/(\pi k)$. The ordinary vertex-cover upper bound has an excess of order $n/\sqrt{k}$. The known binary storage codes give a lower bound of $n/2+2^{k-1}$. [Folded-cube storage codes, Proposition 4](https://arxiv.org/abs/2110.02378)

The exact dimension for every translation-invariant scalar rule in characteristic two is available as a separate kernel-verified checkpoint. [Scalar classification](scalar/README.md)

## Why the construction transfers

Work in the $2k$-cube with the usual edges that flip a single bit and one additional edge at each word joining its complement $c$. This is the antipodal quotient of the original $(2k+1)$-cube. Divide the $2k$ positions in two halves, then flip all bits in the second half to choose coordinates. In these coordinates let $w$ be Hamming weight. Complement sends $w$ to $2k-w$, and parity in the original coordinates is $w+k$ modulo two.

The independent set $J^\ast$ consists of the words of even original parity with $w>k$, and the words of odd original parity with $w<k$. A single-bit edge changes weight by one and changes original parity, so it cannot join the two selected regions across the excluded middle layer. An antipodal edge preserves original parity and switches sides, so it cannot join two selected words either. Each antipodal pair outside the middle layer contributes exactly one word. Thus $ |J^\ast|=(n-\binom{2k}{k})/2 $, which is the ordinary independence number. [Folded-cube independence number](https://mathworld.wolfram.com/FoldedCubeGraph.html)

Identify the middle layer with the $k$-subsets of $[2k]$. Choose a family $D$ in which distinct members intersect in at least two elements. Let $E=cD$, and let $D^-$, $D^+$, and $E^-$ be their lower and upper shadows, obtained by deleting or adding one coordinate. No member of $D$ intersects a member of $E$ in more than $k-2$ coordinates. Therefore $D\cap E=\varnothing$ and $D^-\cap E^-=\varnothing$. Put

$$
P=D\cup E\cup D^-\cup E^-,\qquad Q=D\cup D^+\cup E^-,
\qquad A=V\setminus P,\qquad B=V\setminus Q.
$$


The intersection $P\cap Q=D\cup E^-$ is independent, so $A\cup B$ recovers everything. Pay for $T=D$. The vertices still missing from $A\cap B$ after payment form $cQ\cup D^-$. The vertices of $D^-$ have no neighbors there. They have no cube edges to $E$ by disjointness of the lower shadows, no cube edges to the other shadow layers present, and no antipodal edges to $D^+$ because $cD^-$ is disjoint from $D^+$. Hence $c(B)$ is recovered.

Among the vertices of $J^\ast$, the only ones in the closed neighborhood of $P$ are $D^-\cup E^-$. Indeed the centers have original parity even at the middle, and their selected neighbors are exactly their lower shadows. The lower-shadow vertices lie in the selected odd region and have no selected neighbors, by independence. Define $S=V\setminus(J^\ast\cup D\cup E)$. Every extra omitted vertex outside $P$ is in $J^\ast$ with no neighbor in $P$ or among the other extra omitted vertices. Thus $S$ recovers $A$. The one-cross bound is

$$
|S|+|T|=n-|J^\ast|-|D|.
$$


To choose $D$, fix a block of $2s$ coordinates and take all $k$-sets containing more than $s$ of them. Two such sets have at least two coordinates of that block in common. Complement interchanges strict majorities and strict minorities, leaving exactly $\binom{2s}{s}\binom{2k-2s}{k-s}$ ties. Thus $|D|$ is half the count of middle-layer sets after subtracting the ties, and substitution gives the stated formula. The even block nearest $k$ minimizes the tie count among these majority families. Stirling's formula gives the asymptotic expression.

The disjoint-star construction saves one unit per independent star. The overlapping version pays for many centers but shares their recovery structure. Its bound concerns local storage, guessing, and the corresponding broadcast and fitting-rank reductions. It gives no general storage law for triangle-free or binary Cayley graphs. Both classes contain examples whose storage rates tend to one. [Barg–Schwartz–Yohananov](https://arxiv.org/abs/2212.12117) · [Deng–Huang–Weng–Xiang](https://arxiv.org/abs/2310.04820)
