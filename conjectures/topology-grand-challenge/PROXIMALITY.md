# Conjecture: An orbit-preserving homeomorphism can destroy proximality

Conjecture-track manuscript. The full statement is pending independent publication review. [Evidence and scope](VERIFICATION.md)

Take the three-letter full shift and give all tiles length one. The first tiling uses 1 outside its zero blocks, and the second uses 2. Both place $k$ consecutive zero tiles starting at tile index $4^k$ for every $k\ge1$. At position 65.5 the two tilings agree on an open interval of radius 1.5, inside the three zero tiles starting at 64. These matching intervals grow without bound. The homeomorphism below doubles only tiles of type 2, keeping each point at the same fraction of its tile. It moves the second tiling's third zero block to 125, while the first one's stays at 64. The proof checks the entire infinite family and allows arbitrary independent changes of phase on the image orbits.

## Original question and scope

Clark, *The Dynamics of Tiling Spaces*, Chapter 46, section “The Topological Structure of Tiling Spaces,” asks whether a homeomorphism of one-dimensional tiling spaces necessarily takes a pair of proximal orbits to a proximal pair. He credits Barge and Diamond. The author manuscript labels it 1006 and places it on PDF page 3. Here a pair of orbits is proximal if it has representatives $x,y$ and common times $t_i$ with $|t_i|\to\infty$ and $d(T_{t_i}x,T_{t_i}y)\to0$ in the local tiling metric. The counterexample kills even this phase-flexible relation. Both spaces can be taken to be single-orbit hulls. The second argument gives minimal, aperiodic single-orbit hulls as well. [Clark's manuscript](https://sites.math.unt.edu/~alexc/Clark.pdf#page=3)

## Direct counterexample

For a finite alphabet $A$ and fixed positive lengths $\ell_a$, realize $x\in A^\mathbb Z$ by successive labeled intervals starting with the left endpoint of tile 0 at the origin. Translating the origin within tile 0 gives the equivalent suspension model
$$
 (x,s),\quad 0\le s\le\ell_{x_0},\qquad
 (x,\ell_{x_0})\sim(\sigma x,0).
$$
This quotient is homeomorphic to the local-matching tiling hull via the interval realization. The realization is continuous: agreement on a sufficiently long central symbolic word, together with sufficiently close offsets, gives exact agreement on a large central physical interval after a small translation. It is bijective after the displayed endpoint identification, and the domain is compact and the tiling metric is Hausdorff. Any sequence containing every finite word has dense shift orbit, so a full-shift suspension is the orbit closure of one tiling.

Two positive length assignments on the same alphabet give a homeomorphism by rescaling $s$ to $\ell'_{x_0}s/\ell_{x_0}$. The map respects the endpoint identification and its continuous inverse rescales by the reciprocal. It sends an orbit onto the orbit of the same symbolic sequence.

Use $A=\{0,1,2\}$ and let $x_j=y_j=0$ precisely for $4^k\le j<4^k+k$, $k=1,2,\ldots$. Else $x_j=1$ and $y_j=2$. Put $\ell=(1,1,1)$ and $\ell'=(1,1,2)$. For the initial lengths, proximality follows from the centers $t_k=4^k+k/2$, where the same labeled tilings cover the interval of radius $k/2$ about $t_k$.

With the new lengths, the zero regions have closures
$$
 I_k=[4^k,4^k+k],\qquad
 J_k=[2\cdot4^k-k(k-1)/2,\ 2\cdot4^k-k(k-1)/2+k].
$$
For $J_k$, each of the earlier zero tiles removes one unit from the length obtained by counting every tile before index $4^k$ as length 2. There are $1+\cdots+(k-1)$ such tiles. The two consecutive gaps, $J_k^--I_k^+$ and $I_{k+1}^- - J_k^+$, both tend to $+\infty$, by the displayed formulas. Therefore for every fixed pair of phase shifts $a,b$, the translated zero regions $(I_k-a)$ and $(J_j-b)$ are at distance greater than 1 from each other outside a bounded interval. Indeed after dropping finitely many intervals the interleaving is the same and its consecutive cross-gaps exceed $1+|a-b|$. Each discarded interval is compact. There are no zero tiles far to the left.

Suppose the image orbits had proximal representatives. Along their common escaping times, the local tiling metric would supply a shift tending to zero that makes the labeled patches agree on an interval of length tending to infinity about the origin. The only shared tile label of $x$ and $y$ is 0. In a matched window one may select an interior point of a tile, getting a point in both zero regions after the two phase shifts and the small extra translation. The eventual separation by more than 1 contradicts this, and no match is possible for large negative times either. This proves a negative answer to the whole-orbit formulation.

If prototiles are required to be distinguished by length alone, replace the three source tile types by the three length words $(3,1,2),(3,2,1),(3,1.5,1.5)$. For the target only, change the third word to $(3,4,5)$. These source and target macro lengths are six times the original lengths. The unique marker length 3 starts each word, so nearby tilings reconstruct the same macro word and conversely. This is an invertible local recoding, followed by uniform rescaling of all lengths, and lifts the construction to unmarked intervals.

## Independent mathematical route in minimal hulls

Use the primitive constant-length substitution $\sigma(0)=0001,\ \sigma(1)=0111$. Its one-sided fixed point starting at 0 has $u_{4n}=0,\ u_{4n+3}=1,\ u_{4n+1}=u_{4n+2}=u_n$. A putative positive period congruent to 1 or 3 mod 4 sends a forced 1 to 0 or a forced 0 to 1. A period congruent to 2 equates all $u_n$ to 1 by comparing class 1 to class 3. A period divisible by 4 descends to a smaller period using class 1. Thus the primitive substitution subshift $X$ is aperiodic and minimal. Take roof lengths $(1,\sqrt2)$ in the domain and $(1,1)$ in the target. In the domain, Clark–Sadun Theorem 2.5(3) gives trivial measurable point spectrum, since the image counts of 0 are 3 and 1 and the roof ratio is irrational. The unique shift-invariant measure $\mu$, and the induced invariant suspension probability, have full support. The domain flow is measure weakly mixing, so its product is ergodic.

In the unit-roof model the shift has a factor onto the 4-adic odometer. Here it can be checked without a general factor theorem. Every point is a shift of a substituted point, by minimality and the compact invariant union of the four shifted substitution images. In any such tiling of the word into substituted blocks the first column is all 0, the last all 1, and the two middle columns each contain both symbols by minimality of the parent shift. Hence the phase is unique and locally constant since the four compact sets are disjoint. The parent word is uniquely read from the second position of each block. Iterating gives a compatible clopen phase modulo $4^k$ for each $k$, with shift acting by $+1$. Its image is the whole odometer by compactness and the density of integer translates. Suspending with unit roof gives the factor $S=(\mathbb Z_4\times\mathbb R)/\langle(1,-1)\rangle$, a compact metrizable abelian group with translation along its real subgroup.

The factor is distal, using a translation-invariant metric. Thus proximal target representatives have equal factor images. Proximal target **orbits** must lie above the same real orbit in $S$. Under Haar measure a fixed such orbit has measure zero. In the measurable fundamental domain $\mathbb Z_4\times[0,1)$, with product Haar and Lebesgue measure, its intersection with any horizontal slice is countable. Each point of $\mathbb Z_4$ has Haar measure zero, and each real orbit is a countable union of compact arcs, hence measurable. The target suspension measure pushes to Haar, since the shift factor sends $\mu$ to the odometer probability (uniform on every finite quotient).

Under the fractional-offset homeomorphism, the domain probability becomes equivalent to the unit-roof probability. Its density on $(x,s)\in X\times[0,1)$, relative to $\mu(dx)ds$, is $\ell_{x_0}/\int\ell_{z_0}\,d\mu(z)$. Hence almost every pair of image points has factor images on different real orbits, by Fubini. In the domain, product ergodicity and full support imply almost every pair approaches the diagonal at arbitrarily large common positive times. For each $j$, a ball of radius $1/(2j)$ in the domain has positive measure, and the flow ergodic theorem gives visits to its product with itself at arbitrarily large times almost surely. Intersect these countably many full-measure events. Their intersection with the full-measure set of pairs on different image factor orbits provides the required minimal-hull counterexample.

The ordinary strong-Pisot result is consistent with this construction: the two eigenvalues of the incidence matrix here are $4$ and $2$. For a genuine constant time rescaling the argument could never work, since rescaling the common times preserves the metric convergence under a homeomorphism. The new nonuniform deformation changes the maximal equicontinuous factor and hence the ability to recover proximity using a different phase. A diameter estimate on one representative would miss that distinction. [Clark–Sadun, Theorem 2.5](https://arxiv.org/pdf/math/0201152#page=7) · [Barge–Diamond, strong Pisot setting](https://arxiv.org/abs/math/0509051)

## Status

These are two mathematical arguments in ZFC. The second relies on standard substitution minimality, unique ergodicity and Clark–Sadun's spectral theorem. The first gives an explicit certificate with no spectral or set-theoretic input. Prior-work priority, independent expert review and full formal verification are still pending. This note records an internal candidate answer and no capability, cost or public theorem claim.
