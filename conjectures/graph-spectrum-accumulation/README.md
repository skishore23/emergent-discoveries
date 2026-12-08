# Conjecture: Quantitative cone separation in asymptotic spectrum distance

This research checkpoint includes pinned Lean source and separate kernel replay for the following results in the graph model of de Boer, Buys, and Zuiddam. Independent publication review is pending. [Original questions](https://arxiv.org/html/2404.16763v2#S7)

- **Problem 7.4.** The empty graph and the class of nonempty complete graphs are the only isolated finite classes modulo asymptotic equivalence. The qualitative Lean proof uses strict cone separation without an assumption on the exact fractional chromatic increment. [Manuscript](MANUSCRIPT.md) · [Lean proof](verification/Accumulation.lean)
- **Problem 7.3.** The complement of the categorical product of $K_5$ with the countable shift graph lies at distance at least $1/2$ from every finite graph. [Manuscript](DENSITY.md) · [Lean proof](verification/DensityCounterexample.lean)
- **Problem 7.1 research checkpoint.** The maximum domain for a pentagon map that keeps the original bins is exactly $4^n$ in block length $n$. The statement passes separate kernel replay in the authors’ graph model. The unrestricted left-continuity problem remains open. [Manuscript](LEFT-CONTINUITY.md) · [Lean statement](verification/PentagonCircleSpec.lean)

The stronger quantitative comparison below uses Tardif’s exact formula as an explicit Lean hypothesis. [Proof and priority audit](AUDIT.md) · [Approximation analysis](APPROXIMATION.md) · [Verification and replay](verification/README.md)

## Worked example

Use the seven-cycle $C_7$ as the confusability graph. Its complement records distinguishable symbol pairs, including $0$ and $2$. In the three-layer cone over that complement, omit layer 1. Project layer 0 to its original symbols, send layer 2 to $0$, and send the apex to $2$. The sender and receiver know the cut and this map. Using pairs `(vertex, layer)` as symbols, the auxiliary words `((2,0), apex)` and `((2,0), (4,2))` map to `(2,2)` and `(2,0)`. Their second coordinates remain distinguishable.

## Proposed statement

Let $G$ be a finite simple confusability graph with a pair of distinct nonadjacent vertices. Write $X=\overline G$ and $H_r=\overline{M_r(X)}$ for each integer $r\ge 1$. The graph $M_r(X)$ has $r$ layers numbered $0,\ldots,r-1$ and an apex. Its edges are the original $X$ edges in layer 0, the edges between consecutive layers whose labels are adjacent in $X$, and all edges from the last layer to the apex.

Write $d$ for the asymptotic spectrum distance, $\overline\chi_f$ for fractional clique-cover number, and $\le$ for the existence of a homomorphism between complements. The proposed bounds are

$$
G\le H_{r+1}\le H_r,\qquad
\frac{1}{\sum_{j=0}^{r-1}(\overline\chi_f(G)-1)^j}
\le d(H_r,G)\le \frac{\overline\chi_f(G)}{r}.
$$

The terms are pairwise distinct modulo asymptotic equivalence. The empty graph and the class of nonempty complete graphs are isolated. Their spectral points have constant values 0 and 1, respectively, whereas all spectral values on a noncomplete graph with vertices are at least 2.

## Proof draft

After removing any layer, the part below the cut maps to $X$ by projection. The part above it, including the apex, maps to the two endpoints of a fixed edge of $X$ by alternating endpoints on consecutive layers. After removing just the apex, all layers project to $X$. A vertex survives exactly $r$ of these $r+1$ choices.

Let $N=|V(H_r)|$ and $p=r/(r+1)$. In the $n$-th strong power each word survives a fraction $p^n$ of the products of cuts. At every step, some product of cuts contains at least a fraction $p^n$ of the uncovered words. Thus at most $\lceil p^{-n}(n\log N+1)\rceil$ product sets cover the entire power. Within each set, the coordinatewise map preserves a distinguishing coordinate for each distinguishable pair. Assigning words to their first covering set yields a cohomomorphism into that many disjoint copies of $G^{\boxtimes n}$. Additivity and multiplicativity give $F(H_r)\le F(G)/p$ after taking $n$-th roots and passing to the limit. The base layer gives the reverse comparison. The map from $M_{r+1}(X)$ to $M_r(X)$ sends layer $i$ to $\max(0,i-1)$, preserving the labels and the apex. This proves the ordered chain in the draft.

Tardif’s exact formula gives $\chi_f(M_r(X))-\chi_f(X)=1/\sum_{j=0}^{r-1}(\chi_f(X)-1)^j$. Fractional clique-cover number is a graph spectral point, so this positive difference gives the claimed lower bound and separates all terms. The upper bound uses that fractional clique cover is the maximum spectral evaluation on $G$. The comparison is with the published fraction-graph and vertex-transitive bounds, and with the parameter-specific Mycielski formulas. The step under review is the use of cut maps to obtain uniform control for an arbitrary base graph. [Graph spectrum](https://arxiv.org/abs/1807.00169) · [Vertex-transitive and fraction-graph results](https://arxiv.org/abs/2404.16763v2) · [Tardif’s cone formula](https://doi.org/10.1002/jgt.1025) · [Fractional Haemers comparison](https://arxiv.org/abs/2507.09811)

## Exact finite replay

Run from the repository root with Python and SciPy. The recorded run used Python 3.9.6 and SciPy 1.13.1.

    python3 -B conjectures/graph-spectrum-accumulation/replay.py

The replay checks every cut and adjacent-height map for four cones over $K_2$ and three cones over $\overline{C_7}$. For the largest cone of each family it enumerates the words in powers one through three and checks their cover multiplicities. In the worked case it checks 10,648 words at power three, each in 27 products of cuts. It also proposes primal and dual fractional coloring witnesses with an LP solver and checks feasibility and equality of their objectives using exact rational arithmetic. The height-three cone over $\overline{C_7}$ has checked fractional chromatic value $281/78$.

These are finite tests of the construction and witnesses. The conjecture concerns the topology of the graph spectrum. A strict upper bound on the Shannon capacity of $C_7$ and computability of capacity for arbitrary finite graphs remain open here. [Replay source](replay.py)
