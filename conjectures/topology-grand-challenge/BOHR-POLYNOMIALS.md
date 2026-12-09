# Conjecture: An effective test for Bohr closedness through degree six

Conjecture-track manuscript. The full statement is pending independent publication review. [Evidence and scope](VERIFICATION.md)

Let $P(x)=(2x-1)(x^2-x+2)$. Its values omit 0 on $\mathbb Z$: the linear factor has root $1/2$ and the other factor has discriminant $-7$. Yet 0 is a Bohr limit point. The linear root works in every odd $\mathbb Z_p$. The second factor has a simple root modulo 2 at 0, and Hensel's lemma produces an integral 2-adic root. At modulus 24, for example, $x=14$ gives $P(14)=4968=207\cdot24$. Any putative Bohr separator knows only finitely many characters at once. Kunen and Rudin's theorem guarantees that every such neighbourhood contains a value of $P$ because every congruence has a solution. The exact class below includes this nonclosed cubic and gives a terminating yes-or-no procedure for any supplied cubic or quartic.

## Original problem, established controls and scope

Dikranjan and Shakhmatov, Chapter 41, Problem 53 (global 954), ask which $P\in\mathbb Z[X]$ have $P(\mathbb Z)$ closed in the Bohr topology of $\mathbb Z$. Kunen–Rudin Theorem 5.3 already identifies all Bohr limit points of a nonconstant integer polynomial range as the integers $m$ for which $P(X)-m$ has a root modulo every positive integer. By compactness and the Chinese remainder theorem, this is equivalent to having a root in $\mathbb Z_p$ for each prime $p$. Their Theorem 5.6 classifies quadratics, using $|a|/\gcd(a,b)$ for $P=aX^2+bX+c$. The chapter's informal summary mentions primes dividing $a$ and missing $b$, which can differ from the prime divisors of that quotient. [Published chapter, p. 402](https://www.math.sci.ehime-u.ac.jp/~dima/papers/opit2/structure_theory.pdf#page=14) · [Kunen–Rudin, §§5–6](https://web.math.wisc.edu/logic/kunen/lac.pdf)

The following criterion is for all degrees on the branch of missed values with rational preimages. It is a full decision procedure for degree at most four. It uses the strongest ordinary local-global control, Berend–Bilu's test, on finitely many specified fibers. Their per-fiber algorithm by itself leaves infinitely many possible integer targets $m$. [Berend–Bilu criterion and its generalization](https://arxiv.org/abs/2207.08052)

## Finite criterion

Let $P$ be nonconstant of degree $d$ with leading coefficient $a$. Let $E$ be the finite set of integer critical values, computed as the integer roots of the nonzero resultant $\operatorname{Res}_X(P(X)-Y,P'(X))$. Values outside $E$ have simple fibers over every characteristic-zero field.

Enumerate rational residues $\beta\in(0,1)$ whose reduced denominator $q$ divides $|a|$. If $d$ is even, put $c=-2[X^{d-1}]P/(d a)$. Discard $\beta$ if the polynomial identity $P(X)=P(c-X)$ holds and $c-\beta\in\mathbb Z$. For each remaining $\beta$ and each $p\mid q$, ask the following finite first-order question over the valued field $\mathbb Q_p$:
$$
\exists k,s\in\mathbb Z_p \qquad P(k+\beta)=P(s),\quad P'(s)\ne 0.
\tag{1}
$$
There is a missed integer Bohr limit value having a rational preimage if and only if either one remaining residue passes (1) at all its denominator primes, or some $m\in E$ has a rational root but no integer root and passes the Berend–Bilu test. The search is finite. Macintyre's decidability theorem supplies an exact algorithm for (1). This does not claim a practical complexity bound for quantifier elimination. [Denef on Macintyre quantifier elimination](https://arxiv.org/abs/1108.6237)

### Necessity

Let $m$ be a missed integer limit value with rational preimage $r$. Handle $m\in E$ directly. Otherwise write $r=k+\beta$ with $k\in\mathbb Z$ and $\beta\in[0,1)$. The value is missed, so $\beta\ne0$. The rational root theorem for $P(X)-m$ gives $q\mid |a|$. If the residue were discarded then $c-r$ would be an integer root by the test for discarding. For every $p\mid q$, select an integral local root $s$ of $P(X)-m$. Its simplicity, since $m\notin E$, gives (1).

### Sufficiency

Choose witnesses $k_p,s_p$ in (1). The $p$-adic inverse function theorem at $s_p$ gives a neighbourhood of $P(s_p)$ contained in $P(\mathbb Z_p)$. For $k$ in a sufficiently small open congruence class about $k_p$, continuity gives $P(k+\beta)\in P(\mathbb Z_p)$. Choose a single arithmetic progression of integers $k$ satisfying all these conditions via CRT. For primes $p\nmid q$, $k+\beta$ itself is a local integral root. It follows that the rational number $P(k+\beta)$ is integral at all primes, hence an integer, and is a Bohr limit point.

For all sufficiently large positive $k$ it has no integer preimage. Here is the separate real argument for that step. For an odd-degree polynomial the two tails go to opposite infinities, and each is strictly monotone once outside a compact interval. A value taken on the far positive tail has only one real preimage, namely the noninteger $k+\beta$. For even $d$, set $h=c/2$, $u=k+\beta-h$, and $Q(U)=P(h+U)$. Then $Q(U)=aU^d+O(U^{d-2})$. A competing integral preimage $x$ of a sufficiently large positive-tail argument has to come from the negative tail. Writing $v=h-x>0$, the equality $Q(u)=Q(-v)$ gives first $v/u\to1$ and then $u^d-v^d=O(u^{d-2})$, so $u-v=O(1/u)$. This says $x+k+\beta\to c$. The left side belongs to the discrete coset $\mathbb Z+\beta$. Hence an infinite sequence of competing integral roots would force $x+k+\beta=c$ eventually and the polynomial identity $P(X)=P(c-X)$. Those are exactly the residues discarded at the start. The remaining progression therefore gives infinitely many missed values.

### Why degree at most four is complete

If $P(X)-m$ has no rational root and degree at most four, its square-free part is either irreducible of degree at least two or consists of two distinct irreducible quadratics. In the irreducible case, the splitting-field Galois group acts transitively on the distinct roots and has a fixed-point-free element. Burnside's lemma gives this because the mean number of fixed points is one and the identity fixes at least two. With two quadratics, the elements fixing a root belong to the union of the two proper index-two stabilizers. Two proper subgroups cannot cover a group: if neither contains the other, the product of an element in the first only and an element in the second only lies in neither. Thus there is again a fixed-point-free element on all roots. Chebotarev gives primes of good reduction with this Frobenius conjugacy class, excluding roots modulo those primes and hence excluding $m$ from the Bohr closure. This covers repeated factors because at good primes the square-free part has the same distinct root set as the original polynomial.

A monic polynomial of degree at most four therefore always has closed range. An implementation can return closed immediately in this case. The analogous inference fails in degree five. For example $P=(X^3-19)(X^2+X+1)$ has no rational root and is intersective. For $p\ne3,19$ with $p\equiv2\bmod3$, the cube map is a bijection on $\mathbb F_p^\times$ and the root of the first factor is simple. For $p\equiv1\bmod3$, the second factor has a simple primitive cube root of unity, including at 19. At $p=3$, 19 is a 3-adic cube because $19\equiv1\bmod9$. Explicitly, $(1+3t)^3=1+9(t+3t^2+3t^3)$, and $t+3t^2+3t^3=2$ has a simple solution mod 3 and lifts. The missing rootless branch is a real obstacle to extending the rational test unchanged. [Degree-five intersectivity classification and local tests](https://uwspace.uwaterloo.ca/items/baef0bb0-3712-4117-81b5-c068944ae100/full)

## A discriminant bound for quintics and sextics

Let $d$ be five or six and $\Delta(Y)=\operatorname{disc}_X(P(X)-Y)$. Factor $\Delta(Y)=cB(Y)^2D(Y)$ with $c\in\mathbb Z\setminus\{0\}$, $B,D\in\mathbb Z[Y]$ and $D$ square-free. Suppose $\deg D\ge3$. This includes the case where the $d-1$ critical points are simple and their critical values are distinct. There is then a terminating decision procedure for the original Bohr-closedness question on $P$. Apply the finite rational-preimage criterion first. Check all $m\in E$ individually, including those with no rational preimage. Any remaining missed limit value with no rational preimage satisfies
$$
z^2=cD(m)\quad\text{for some } z\in\mathbb Z .
$$
Indeed $\Delta(m)$ is an integer square, $B(m)\ne0$, and a rational square root of an integer is integral. Baker's effective bounds for the hyperelliptic equation provide a finite computable candidate list for $m$. For each candidate, the Berend–Bilu decision and the ordinary integer root test give the exact answer. [Baker, effective bounds](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/bounds-for-the-solutions-of-the-hyperelliptic-equation/11DFBD7521F4AE6888016B955C73089D)

To prove the square-discriminant condition, the local hypothesis and Chebotarev require that every element of the splitting-field Galois group $G$ fix a root. The noncritical fiber is separable. With no rational root, the only factorization that avoids a single transitive factor of degree five is $2+3$. In particular $G$ embeds into $C_2\times H$, with surjective projections, where $H$ is the transitive Galois group of the irreducible cubic. Take any 3-cycle in $H$. Any lift to $G$ must fix both quadratic roots, because it fixes none of the cubic roots. A kernel element $(-1,1)$ for the projection $G\to H$ could be multiplied by that lift to give a fixed-point-free element. Hence $G\to H$ is injective. Thus $G$ is the graph of a surjective homomorphism $H\to C_2$. This forces $H=S_3$ and the map is its sign character. The action of $G$ on the five roots therefore has even sign, since the signs on the two orbits agree. That makes the discriminant a square in $\mathbb Q$, and its integral coefficients make it an integer square for integer $m$.

For degree six, the rootless reducible patterns are $3+3$, $2+4$, and $2+2+2$.

1. For $3+3$, a Sylow 3-subgroup of $G$ projects onto the Sylow 3-subgroup on each cubic. It is a subgroup of $C_3^2$ with both projections nonzero and therefore has an element with both coordinates nonzero. Such an element fixes no root.
2. For $2+4$, write $G\le C_2\times H$ with $H\le S_4$ transitive. A lift of any derangement in $H$ must fix the two quadratic roots. As in the $2+3$ case this forces the projection $G\to H$ to be injective. It gives a surjective character $\chi:H\to C_2$ trivial on every derangement. Select a Sylow 2-subgroup $J$ of $H$ containing a Sylow 2-subgroup of a point stabilizer. Its orbit on that point has size four by orbit-stabilizer, and the character is nontrivial on $J$. If $|J|=4$, the action is regular, so the derangements include every nonidentity element. If $|J|=8$, it is a dihedral Sylow 2-subgroup of $S_4$ acting on a square. A quarter-turn $r$ is a derangement, so $\chi(r)=1$. Nontriviality would make the character negative on all $sr^j$ for a reflection $s$. Two of these reflections are edge-axis reflections and fix no vertex, a contradiction.
3. For $2+2+2$, $G$ is a subspace of $\mathbb F_2^3$ with each coordinate projection nonzero but omitting $(1,1,1)$. Dimension one would require the generator $(1,1,1)$; dimension three is also excluded. So it is the kernel of a nonzero linear functional of odd weight. Weight one would make one coordinate projection zero. The only remaining functional sums all three coordinates. Each group element therefore acts by an even permutation.

The irreducible sextic case supplies a derangement by transitivity. These cover all degree-six cases and yield the square-discriminant condition.

The worked degree-five obstruction above has
$$
\Delta(Y)=3125Y^4+155844Y^3-6659172Y^2+
95738112Y+3069603216 .
$$
The gcd of this quartic and its derivative is 1, and $\Delta(0)=55404^2$. So the genus-one step applies to a class with actual missed values. The square-discriminant condition is a filter and the final local-root checks are still needed.

## Removing the discriminant hypothesis for sextics

The $2+2+2$ restriction above also bounds **every** rootless noncritical candidate target of a sextic, without a condition on $\Delta$. This follow-up arose because the discriminant method stops on square-free parts of degree one. Instead fix the complex geometry of the three quadratic factors in the original fiber.

Let $P(X)=aX^6+bX^5+\cdots$, $h=-b/(6a)$ and $Q(W)=P(h+W)=aW^6+\sum_{j=0}^4q_jW^j$. For $m\ne0$, put $R=(|m|/|a|)^{1/6}$. For large $R$, the six roots of $Q(W)-m$ lie one each in disks of radius $K/R$ around the points $R\zeta$, where $\zeta^6=\operatorname{sgn}(m/a)$. Here $K>32(3/2)^4\sum_j|q_j|/|a|$ is any fixed positive rational. To see this, take $R\ge1$ and $R^2>2K$. On a disk boundary, the distance to its center is $K/R$ and the distances to the other five centers are at least $R/2$. Thus $\lvert aW^6-m\rvert\ge |a|KR^4/32$; $|W|\le3R/2$ gives a smaller bound for the lower-degree terms. Rouché's theorem then gives the individual root counts. All these estimates are effective in the coefficients.

A $2+2+2$ factorization over $\mathbb Q$ must group each nonreal root with its complex conjugate, and group the two real roots if present. When $m/a>0$, the near-$R$ and near-$-R$ roots are real by conjugation and the uniqueness in their disks. When $m/a<0$, the roots near $iR$ and $-iR$ are nonreal conjugates. In either case one quadratic factor has its two roots in the disks at opposite centers $R\zeta$ and $-R\zeta$. The sum of its roots in the $X$ coordinate differs from $2h=-b/(3a)$ by at most $2K/R$. Any rational factor can be represented by a primitive integral factor with leading coefficient dividing $a$, by Gauss's lemma. Its root sum therefore lies in $\frac1{|a|}\mathbb Z$, and $2h$ lies in $\frac1{3|a|}\mathbb Z$. For $R>6|a|K$, their difference is smaller than the lattice spacing, and the root sum equals $2h$.

The centered pair is now exactly $W,-W$. If $Q(W)-Q(-W)$ is not identically zero, the pair can occur only at a root of this fixed polynomial. Its roots are bounded by the standard Cauchy coefficient bound. Taking $R$ larger than that bound plus $1+K$ excludes the pair. Hence a nonsymmetric sextic has no rootless locally soluble fibers beyond an explicit bound on $|m|$.

If $Q(W)=Q(-W)$, reflection about $h$ permutes the roots of every fiber. For large $R$ it exchanges the two nonreal conjugate pairs in the remaining four disks, as is seen on the regular hexagon of centers for either sign of $m/a$. Their two quadratic factors have the same splitting field over $\mathbb Q$, because the reflection is rational. The two quadratic characters are identical. This is impossible in the even $2+2+2$ subgroup established above, whose three coordinate characters are different. Hence the symmetric sextic too has no rootless locally soluble fibers beyond an explicit bound.

This completes the sextic decision procedure. Use the finite rational-residue test, check critical values separately, and check all remaining integer targets within the explicit bound using Berend–Bilu and the integer root test.

For an explicit locally soluble rootless sextic take $P(X)=(X^2-13)(X^2-17)(X^2-221)$. Zero is a missed Bohr limit value. None of the constants is a rational square. At every odd prime other than 13 and 17, at least one constant is a nonzero quadratic residue because the last is the product of the other two. At 13 the constant 17 reduces to $2^2$, and at 17 the constant 13 reduces to $8^2$. These simple roots lift. At 2, $17\equiv1\pmod8$ guarantees a square root in $\mathbb Z_2$. This symmetric sextic illustrates why the bound allows finitely many genuine rootless candidates.

## A second effective filter in the quintic case

Write $P(h+W)/a=W^5+AW^3+BW^2+CW+D_0$ with the center $h=-[X^4]P/(5a)$. A $2+3$ factorization of the centered monic fiber has form
$$
(W^2-sW+p)(W^3+sW^2+uW+v).
$$
Comparing coefficients gives $u=A+s^2-p$, $v=B+s(A+s^2-2p)$ and
$$
(2p-3s^2-A)^2=5s^4+2As^2-4Bs+(A^2-4C).
\tag{2}
$$
The center is fixed, and the leading coefficient of a primitive integral quadratic factor in the original coordinate divides $a$. Thus $s$ and $p$ have uniformly bounded denominators in terms of $P$ alone. For example, $|a|\operatorname{den}(h)^2$ is a common denominator after translating the coefficients. Scale $s$ to an integer argument and the left root to an integer using these fixed denominators. If the square-free part of the right polynomial in (2) has degree at least three, effective hyperelliptic bounds again give finitely many possibilities. Removing a square factor can be done after clearing denominators, exactly as for $\Delta$. Each recovered $s,p$ determines the target $m=P(h)-apv$. This filter uses the factorization itself and applies regardless of the multiplicities of the critical values in $\Delta$.

If the square-free part of (2) has degree zero, its leading coefficient 5 gives a nonsquare constant rational square class, so only zeros of its square factor can occur. Those targets are finite too. Similarly, in the original discriminant route for quintics, when $D$ has degree zero the leading coefficient of $\Delta(Y)$ is $5^5a^4$, giving nonsquare class 5 and excluding noncritical square discriminants. The quintic branch left by these two tests requires degree two in both square-free parts.

## Completing the quintic case

Suppose both remaining square-free parts have degree two. Put $R(s)=5s^4+2As^2-4Bs+(A^2-4C)$. Then $R(s)=(s-r)^2R_2(s)$, where $R_2$ is separable quadratic with leading coefficient 5 and $r\in\mathbb Q$. In fact the degree of $R$ allows only one repeated root, so this root is fixed by Galois. At $s=r$ equation (2) gives one value of $p$ and hence one target $m$. For $s\ne r$, set $t=(2p-3s^2-A)/(s-r)$. On the conic $t^2=R_2(s)$ recover
$$
p=\tfrac12(3s^2+A+(s-r)t),\quad
v=B+s(A+s^2-2p),\quad m=P(h)-apv.
$$
The rootless locally soluble targets now give rational points on the curve
$$
t^2=R_2(s),\qquad y^2=cD\bigl(m(s,t)\bigr),
\tag{3}
$$
with $Ns\in\mathbb Z$ for the fixed denominator bound $N=|a|\operatorname{den}(h)^2$. This last condition uses the coefficient of the actual quadratic factor in the original fiber. We only need to bound points with this integral coordinate.

**Geometric irreducibility.** The multiplicity of a critical value in $\Delta$ is the sum of the multiplicities in $P'$ of its critical points. These multiplicities sum to four. Exactly two are odd because $\deg D=2$, so at least one of them is one. The corresponding value has a single simple critical point above it. In the complex covering $P(X)=m$, a small loop about that value induces a transposition. The covering has transitive geometric monodromy, because its source is a complex line with finitely many points removed, and prime degree five makes the action primitive. The graph on five letters formed by the conjugates of that transposition has its connected components as blocks. Primitivity and the presence of an edge make the graph connected. Edge transpositions of a connected graph generate the symmetric group, so the geometric monodromy is $S_5$.

Over a generic target, the conic with projection $m(s,t)$ parametrizes the ten two-element subsets of the five roots. Indeed the sum and product identify the unordered pair, the displayed coefficient comparison produces the complementary cubic, and the exceptional $s=r$ contributes only one target. Appending $y$ in (3) appends a choice of sign for the square root of the discriminant, since $\Delta=cB(Y)^2D(Y)$. The resulting action on a pair and a sign is transitive: $S_5$ is transitive on pairs and the stabilizer of a pair contains an odd permutation. This proves geometric irreducibility of the cover and hence of (3). To see that the affine equations add no component supported over an exceptional target, the underlying conic is integral over $\mathbb C$, and its extension by the monic equation for $y$ is free over its coordinate ring and integral at the generic point.

**Two closed points at infinity.** The projective conic has two geometric points above $s=\infty$, with $t/s=\pm\sqrt 5$, at each of which $s$ has a simple pole. Write $k=(3\pm\sqrt 5)/2$ respectively. The displayed formulas give $p/s^2\to k$ and $v/s^3\to 1-2k$, both nonzero, so $m$ has a pole of order five there. The leading coefficient of $cD$ is $5\lambda^2$ for a nonzero rational $\lambda$, because that of $\Delta$ is $5^5a^4$ and the factor $B^2$ has square leading coefficient. At either conic point the equation for $y/m$ reduces to $(y/m)^2=5\lambda^2$, with simple roots. Thus each point splits into two distinct unramified points over $\mathbb Q(\sqrt5)$ in the smooth projective model of (3). The four geometric poles of $s$ are indexed by the independent signs of $t/s$ and $y/m$, and rational Galois conjugation flips both signs together. Their support consists of two closed points over $\mathbb Q$.

**Effective enumeration.** Apply geometric Runge to the smooth projective model of (3) with function $Ns$, ground field $\mathbb Q$ and the real place alone. Its pole support has two rational components and there is one place, so the rational points with $Ns$ integral form a finite effectively computable list. A smooth rational point of the affine curve lifts to a rational point of this model. Singular affine points lie in a finite algebraic set and can be computed directly, including any rational images without rational lifts. Evaluate $m(s,t)$ at the resulting points and check its integrality and the original local and integer root tests. Together with the critical and rational-preimage checks, this is a terminating decision procedure for **all** quintics. [Levin, geometric Runge theorem](https://www.numdam.org/item/10.5802/jtnb.634.pdf#page=3)

## Arithmetic checks and limits

For a direct check of the chapter's quadratic summary, take $P=36X^2+6X$, $m=12$. Then $P(X)-12=6(3X+2)(2X-1)$. The two roots are $-2/3$ and $1/2$, and each prime has an integral root. Both primes dividing 36 also divide 6. This example agrees with the primary theorem, in which $36/\gcd(36,6)=6$ has two prime divisors.

The all-degree Bohr–congruence equivalence and quadratic classification are established literature. The candidate contributions are the finite elimination of all noncritical rational-preimage cases and the decision procedure through degree six. Degrees above six remain unresolved by these arguments. The proofs are internal and novelty, expert acceptance and formal verification remain pending.
