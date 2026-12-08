# A countable graph separated from every finite graph in spectral distance

Suppose a channel uses symbols $(a,i,j)$ with $a\in\{1,\dots,5\}$ and $i<j$ natural numbers. Its distinguishability rule says that two symbols must have different first labels and their ordered pairs must form a shift, such as $(0,1)$ followed by $(1,2)$. An encoder and verifier who know the rule can cover the confusability graph by the five first-label classes. On any finite sample, they can use a fractional cover of cost four instead. Assign one bit to each endpoint in the sample and keep the symbols whose first endpoint is marked 1 and second endpoint 0. For example, markings $1,0,0$ at $0,1,2$ keep every label on $(0,1)$ and omit $(1,2)$. Each symbol survives a quarter of the assignments, and retained pairs cannot form a shift.

**Theorem.** Let $S$ be the shift graph on pairs of natural numbers $i<j$, with edges between $(i,j)$ and $(j,k)$ for $i<j<k$. Set $X=\overline{K_5\times S}$, where $\times$ is the categorical graph product. In the asymptotic spectrum distance of de Boer, Buys and Zuiddam,

$$
d(X,G)\ge \tfrac12\qquad\text{for every finite graph }G.
$$

Thus finite graphs are not dense in the paper’s infinite graph space, answering Problem 7.3 in the negative. The graph $X$ is countable, and its five first-label classes are cliques, so it belongs to that space. The argument below is for any first-label alphabet of size $m\ge 5$. [Original problem and definition of the class](https://arxiv.org/html/2404.16763v2#S7)

## Why the global cost survives every power

The shift graph has no finite proper coloring. In a proposed finite coloring, associate to each index $i$ the set of colors on pairs $(i,j)$ with $j>i$. For $i<j$, the color of $(i,j)$ is in the set at $i$ and absent at $j$. Thus infinitely many indices give distinct subsets of a finite palette.

Write $X_m=\overline{K_m\times S}$. The complement of the strong power $X_m^{\boxtimes n}$ joins words if some coordinate is distinguishable. Restrict to words whose shift pair is the same in every coordinate. On these words the complement induces precisely $K_{m^n}\times S$: there is an edge when the two words have different first-label strings and the two repeated shift pairs are adjacent.

For any $M\ge 1$, a proper $q$-coloring of $K_M\times S$ with $q<M$ would give a finite coloring of $S$. Associate to each shift pair its length-$M$ vector of colors. Adjacent shift pairs cannot have identical vectors, since such a vector would have a repeated color in two distinct positions. Those positions give an edge of $K_M\times S$ with equal colors. Hence the vector is a color from a finite set and yields the contradiction. In the other direction the first-label string gives a clique cover of the strong power of size $m^n$. Therefore

$$
\overline\chi(X_m^{\boxtimes n})=m^n\quad(n\ge 1).
$$

The maximal spectral evaluation of $X_m$ is $m$ by the asymptotic rank identity and compactness. Choose an infinite spectral point $F$ with $F(X_m)=m$. [Infinite duality, Theorem 4.5 and Remark 4.6](https://arxiv.org/html/2404.16763v2#S4.SS2)

## Why the gap separates the graph from arbitrary finite approximants

For any finite spectral point $f$ define

$$
f_*(Y)=\sup_{U\subseteq V(Y)\text{ finite}} f(Y[U]).
$$

A finite clique cover of $Y$ bounds the supremum. A cohomomorphism sends any finite domain into a finite induced target, so this extension is monotone. For disjoint unions and strong products every finite induced subgraph sits inside the union or product of its finite projections. Conversely, all such unions and products occur as induced subgraphs. This proves additivity and multiplicativity by taking suprema. On any finite graph, the full vertex set attains the supremum. Thus $f_*$ is an infinite spectral point with restriction $f$.

Take $f$ to be the restriction of $F$. On finite graphs $f\le\overline\chi_f$. The bit-cut cover from the worked example applies to every finite induced subgraph of $X_m$, so $f_*(X_m)\le4$. For any finite $G$, the evaluations $F(G)$ and $f_*(G)$ coincide. Their evaluations on $X_m$ differ by at least $m-4$. Each evaluation changes by at most $d(X_m,G)$. Adding the two inequalities gives $d(X_m,G)\ge (m-4)/2$. Taking $m=5$ proves the stated bound. [Maximum finite spectral point, Theorem 2.1](https://arxiv.org/html/2404.16763v2#S2.SS1)

## Attribution and scope

The shift graph is due to Erdős and Hajnal. The finite coloring obstruction for the categorical product with a complete graph has precedents in work on Hedetniemi’s conjecture. Leader and Levin established earlier gaps between palette-based fractional coloring of an infinite graph and the supremum over its finite subgraphs. Levin’s bounded example uses a disjoint union of twice-subdivided complete graphs. The present Codex analysis for Emergent uses the diagonal copy of $K_{m^n}\times S$ in each distinguishability power and the two spectral extensions to obtain a metric gap from **every** finite graph. The priority search found the component precedents and no earlier statement of this metric result. Specialist review of priority and scope remains pending. [Shift graphs](https://doi.org/10.1016/j.jctb.2016.10.004) · [Categorical product](https://doi.org/10.1017/S0017089502010066) · [Leader](https://doi.org/10.1002/jgt.3190200404) · [Levin's example in Fractional Graph Theory, §3.10](https://www.ams.jhu.edu/ers/wp-content/uploads/2015/12/fgt.pdf#page=67)

The pointwise limit of finite-induced-subgraph evaluations can stall below an infinite spectral value even with a uniform bound on the ordinary clique-cover number. The global obstruction uses a finite-coloring requirement at each power, so taking the growth rate after taking the union of finite induced subgraphs matters. This argument does not decide Problem 7.2, rational left continuity, or computability of Shannon capacity.
