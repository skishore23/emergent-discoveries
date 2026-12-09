# Conjecture: Torus bundles can lie outside the Kronecker homotopy classes

Conjecture-track manuscript. The full statement is pending independent publication review. [Evidence and scope](VERIFICATION.md)

In the unit-tile period-doubling suspension, let a circle-valued map make one turn while traversing a 0-tile and two turns on a 1-tile. Its fibers are totally disconnected, and local bundle charts are obtained by splitting each 1-tile in half for the purpose of describing the projection. The first 21 letters of the period-doubling fixed point contain six 1s, so the map winds 27 times along the 21-tile segment. The discrepancy from $21(4/3)=28$ grows without bound on an infinite sequence of segments. Any homotopy to a Kronecker factor would bound this discrepancy. This gives a concrete unit-roof example for Clark's general bundle question.

## The Penrose hull

Question 1004 in Clark's author manuscript asks if every bundle projection from the Penrose translation hull $\mathcal P$ to $\mathbb T^2$ is homotopic to a map factoring the action to a Kronecker action. Question 1005 allows a $d$-dimensional tiling flow with pure point discrete spectrum and asks the same for a projection to $\mathbb T^d$ with totally disconnected fiber. The following argument constructs an actual bundle projection of the Penrose hull with a non-eigenfunction homotopy class. [Clark manuscript, p. 3](https://sites.math.unt.edu/~alexc/Clark.pdf#page=3)

The translation hull is minimal. Its group of continuous eigenvalues is isomorphic to $\mathbb Z^4$ and its integral first Čech cohomology is $\mathbb Z^5$. Continuous eigenfunctions for one frequency differ by a constant translation of the circle, since their difference is invariant. Thus the subgroup $E\subseteq \check H^1(\mathcal P;\mathbb Z)$ consisting of eigenfunction classes has rank at most four. Pick a circle map $f$ representing an integral class outside $E$, using the representation of first Čech cohomology by circle-valued maps on compact metrizable spaces. Let $g:\mathcal P\to\mathbb T^2$ be the product of two continuous eigenfunctions with linearly independent frequencies. Consequently $g(T_t x)=g(x)+Lt\bmod\mathbb Z^2$ for a nonsingular $2\times2$ real matrix $L$. One can choose independent frequencies among the directions of the rotationally symmetric Penrose module. [Clark–Sadun, Penrose calculation](https://arxiv.org/abs/math/0306214) · [Eigenfunctions and Čech cohomology](https://arxiv.org/abs/1204.1432)

Regard $f$ temporarily as circle-valued in the unit complex numbers. Convolve $f$ along the $\mathbb R^2$ action against a nonnegative smooth kernel $\rho$ supported sufficiently close to zero, with integral one. Compactness and joint continuity ensure that the result $b(x)=\int\rho(u)f(T_u x)\,du$ satisfies $\lvert b(x)-f(x)\rvert<1/2$ uniformly. Normalize $b$ to a circle map $f_1=b/|b|$. Normalizing the straight interpolation gives the homotopy $f\simeq f_1$. This map has a continuous, bounded derivative along leaves, by differentiating the shifted convolution kernel.

Choose an integer $N$ so large that $NL$ has smallest singular value larger than a bound $K$ for the derivative of $f_1$ in additive circle coordinates. Define
$$
p(x)=N g(x)+(f_1(x),0)\pmod{\mathbb Z^2}.
$$
On the leaf through $x$, the increment map $p(T_t x)-p(x)$ has a unique lift based at 0,
$$
F_x(t)=NLt+b_x(t),\qquad b_x(0)=0 .
$$
Here $b_x$ is the lift of $(f_1(T_t x)-f_1(x),0)$ and is $K$-Lipschitz. For example $b_x(t)$ is obtained by integrating the continuous angular derivative along $u\mapsto T_{ut}x$ for $0\le u\le1$, which also establishes joint continuity in $x,t$. For each desired displacement $z\in\mathbb R^2$, the map $t\mapsto(NL)^{-1}(z-b_x(t))$ is a contraction, with fixed point $t_x(z)$. These fixed points depend continuously on $x,z$ by the uniform contraction factor. Uniqueness of lifted increments gives the cocycle identity $F_x(t+s)=F_x(t)+F_{T_t x}(s)$.

For a small torus coordinate ball $U$ around $y_0$, write $\delta(y)$ for its displacement lift from $y_0$. The bundle chart is
$$
(x,y)\longmapsto T_{t_x(\delta(y))}x,\qquad (x,y)\in p^{-1}(y_0)\times U.
$$
The inverse sends $w\in p^{-1}(U)$ to $(T_{t_w(-\delta(p(w)))}w,p(w))$ by the cocycle identity. Surjectivity follows from surjectivity of each $F_x$. In a standard foliated flow box of the tiling hull, the fiber locally meets each nearby plaque in exactly one point. Existence and continuous dependence follow by solving the same equation with small displacement on each neighboring plaque. The fiber is therefore locally homeomorphic to a clopen subspace of a zero-dimensional transversal. It is compact and zero-dimensional, in particular totally disconnected. This checks the bundle property itself.

The first coordinate of $p$ represents $N[g_1]+[f]$, outside $E$. Every circle coordinate of a map factoring to an action on $\mathbb T^2$ by translations is a continuous eigenfunction (the trivial character frequency is allowed). Homotopy of torus maps gives homotopy of their first coordinates, contradicting the class calculation. This gives a negative answer for Question 1004, and also for Question 1005 since the Penrose translation flow has pure point spectrum. No assertion of historical priority follows from applying the known cohomology and eigenvalue computations. [Penrose pure point context](https://link.springer.com/article/10.1007/s40598-016-0046-6) · [Ordinary torus fibration methods](https://arxiv.org/abs/1506.02006)

## A direct one-dimensional argument for Question 1005

Let $X$ be the period-doubling subshift $0\mapsto01,\ 1\mapsto00$, with shift $\sigma$ and unit-roof suspension. Its pure point spectrum follows from its classical coincidence. It can also be seen from the fixed word $u_n=v_2(n+1)\bmod2$. For $z\in\mathbb Z_2\setminus\mathbb Z$, the map $z\mapsto(v_2(z+n+1)\bmod2)_{n\in\mathbb Z}$ is defined, measurable and intertwines addition by 1 with the shift. Each of its finite words occurs in $u$ by 2-adic approximation at a point where all the involved valuations are finite and locally constant. Haar probability therefore pushes to the unique invariant probability, by primitivity. Its unit suspension is a measurable factor of the dyadic solenoid translation, which has pure point spectrum by the compact abelian group character theorem. [Period-doubling spectra and eigenclasses](https://arxiv.org/abs/1204.1432) · [Period-doubling diffraction](https://arxiv.org/abs/1007.0707)

For the unit-roof suspension put $p([x,s])=(1+x_0)s\bmod1$. For each $x$, the endpoints go to zero as required by the suspension identification. Put $Y=\{(x,j):0\le j<1+x_0\}$ with $j$ integral and move $(x,j)$ to the next $j$, or to $(\sigma x,0)$ from the last $j$. This is a homeomorphism of a compact zero-dimensional space. The map $p$ is the circle-coordinate bundle of the unit suspension on $Y$: subdivide $[x,0\le s\le1]$ into $1+x_0$ equal subintervals and use normalized fractional offset in each. The subdivision gives homeomorphic quotients and identifies $p$ with the bundle projection.

Suppose $p$ were homotopic to a circle factor of frequency $\lambda$. Their difference would have a continuous real lift $G$, by the homotopy lifting property of $\mathbb R\to\mathbb R/\mathbb Z$. Thus along the original flow and for any $x$
$$
\sum_{i=0}^{n-1}(1+x_i)-\lambda n=G(T_n[x,0])-G([x,0]).
$$
The right side is uniformly bounded. Take a two-sided point extending the nonnegative fixed word; primitivity and recurrence supply such an extension by compactness. For $D(n)=3\sum_{i<n}u_i-n$, the exact substitution recurrences $u_{2i}=0,\ u_{2i+1}=1-u_i$ give $D(2n)=-D(n)$ and $D(2n+1)=-D(n)-1$. Along powers of two this bounds $D(n)$, forcing $\lambda=4/3$. But $D(4n+1)=D(n)-1$, so at $n_k=(4^k-1)/3$, $D(n_k)=-k$. The discrepancy is $D(n_k)/3$, which is unbounded. This contradicts the lift.

## Scope and control

The genuine Kronecker projections cited in the chapter are the positive control. The Penrose perturbation preserves a bundle structure and changes an integral class that cannot belong to a Kronecker projection. The period-doubling calculation gives an independent obstruction using only winding along one orbit, with full pure point input. The examples address the original questions without any extra set-theoretic hypotheses. Proofs and source matches are internal and pending outside review. There is no new claim about Penrose cohomology, period-doubling spectrum or the novelty of the proof technique.
