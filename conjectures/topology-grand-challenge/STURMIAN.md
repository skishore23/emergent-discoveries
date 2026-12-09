# Conjecture: A constant time change for finite-local Sturmian deformations

Conjecture-track manuscript. The full statement is pending independent publication review. [Evidence and scope](VERIFICATION.md)

The question on a non-substitutive Sturmian tiling asks what remains of the flow after changing the two tile lengths. In the rotation coding with irrational slope $\alpha$, a finite segment of $n$ letters has total length $n\bar r+(\ell_1-\ell_0)(u(x)-u(\sigma^n x))$, where $\bar r=(1-\alpha)\ell_0+\alpha\ell_1$. The boundary term depends only on the two current configurations. Removing it from the suspension coordinate gives a translation conjugacy to the constant-roof model. The proof below also covers positive lengths assigned to finitely collared tile types.

## Original scope

Question 1007 in Clark's manuscript asks whether a Sturmian tiling space and its deformation are linearly equivalent. The chapter describes a deformation as changing tile sizes or shapes while keeping the combinatorics. In one dimension, where shapes are intervals, this argument covers assignments depending on the two prototiles or on any finite collaring. Question 1010 asks whether a tiling space based on a Sturmian sequence can be topologically weakly mixing. The negative answer here is for the same finite-local tiling semantics. An arbitrary continuous roof on a Cantor suspension has a different hypothesis. [Clark manuscript, p. 4](https://sites.math.unt.edu/~alexc/Clark.pdf#page=4) · [Modern Sturmian and Denjoy formulation](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/isogenies-of-minimal-cantor-systems-from-sturmian-to-denjoy-and-interval-exchanges/E21F5060B43FFCCB68663A6AA6694637)

## Proof

Let $X_\alpha$ be the two-sided Sturmian subshift, given by the closure of the codings of nonsingular $t\in[0,1)$ with
$$
x_j=\lfloor t+(j+1)\alpha\rfloor-\lfloor t+j\alpha\rfloor .
$$
A nonsingular $t$ belongs to none of the endpoints $-j\alpha\bmod1$. Consider the compact closure of the graph of the coding in $X_\alpha\times[0,1]$. Distinct lifts $t<t'$ yield different symbolic points. For $t,t'$ with both below $1$, choose $n$ with $-n\alpha\bmod1\in(t,t')$, using irrational rotation density. Then $\lfloor t+n\alpha\rfloor$ and $\lfloor t'+n\alpha\rfloor$ differ, which is detected by the first $n$ letters even for one-sided limits at either endpoint. The same argument works when the larger lift equals 1, by approaching it from below and using an interior cut. In particular the two sides at the cut 0 have different symbols at index zero. Hence the projection of the compact graph to $X_\alpha$ is a continuous bijection, and the lift $u(x)\in[0,1]$ is continuous. On nonsingular points, and hence on the closure,
$$
u(\sigma x)=u(x)+\alpha-x_0 .
$$

The two-length roof $r(x)=\ell_0+(\ell_1-\ell_0)x_0$ therefore satisfies $r=\bar r+g-g\circ\sigma$ with $g=(\ell_1-\ell_0)u$. For finite-local roofs, every cylinder indicator is a step function of the nonsingular $t$ on a finite partition with endpoints in $\{-j\alpha\bmod1:j\in\mathbb Z\}$. A tail indicator for the cut $1-\{j\alpha\}$, $j\ne0$, extends continuously to the symbolic split endpoints as
$$
u(x)+\{j\alpha\}-u(\sigma^j x).
$$
On the nonsingular points the formula is the floor-crossing identity, and the right side fixes the extension uniquely. Indicators of the finite partition atoms are differences of tail indicators and constants. Thus any finite-local real roof is a constant plus a finite linear combination of $u-u\circ\sigma^j$. Each of these is $g_j-g_j\circ\sigma$ by finite telescoping, for positive and negative $j$. The constant is the integral of the roof against the invariant probability, which is positive for a positive roof.

Writing $r=c+g-g\circ\sigma$, the map
$$
[x,s]_r\longmapsto [x,s-g(x)]_c
$$
respects the endpoint gluing and commutes with real translations. Its inverse adds $g(x)$. Constant roofs of different positive lengths are linearly equivalent by uniform rescaling. The map $[x,s]_c\mapsto\exp(2\pi i s/c)$ is a nonconstant continuous eigenfunction, so none of these finite-local Sturmian tiling flows is topologically weakly mixing. No bound on continued-fraction coefficients is needed.

The substitution Sturmian case was already recorded by Clark. The proof uses standard mechanical coding everywhere and explicitly treats the split endpoints and negative powers of the shift. Literature priority of this formulation is unresolved. It remains internal pending source and expert review.
