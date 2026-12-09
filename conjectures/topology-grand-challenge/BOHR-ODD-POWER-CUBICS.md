# Conjecture: Effective Bohr closedness for odd powers of cubics

Conjecture-track manuscript. The full statement is pending independent publication review. [Evidence and scope](VERIFICATION.md)

Consider $P(X)=(X^3-X)^3$. If an integer $m$ is a Bohr limit value, then at every prime $m$ is a cube of an integral local value. The valuations force $m=n^3$ for an integer $n$. The original integer root question is now $x^3-x=n$. A local root may instead give $x^3-x=\zeta n$ for a nontrivial cube root of unity. At primes that lack such a root of unity this option disappears. The only possible irreducible cubic fiber surviving the resulting Frobenius test has discriminant in square class $-3$. Here the discriminant is $4-27n^2$, so it cannot be $-3$ times a square even modulo 3. The polynomial has closed Bohr range. The proof below gives a terminating test for every odd power of a cubic. [Kunen–Rudin, closure criterion](https://web.math.wisc.edu/logic/kunen/lac.pdf)

## Claim

Let $P(X)=aQ(X)^d+c$, with $a,c\in\mathbb Z$, $a\ne0$, $d\ge3$ odd and $Q\in\mathbb Z[X]$ cubic. There is a terminating test for Bohr closedness of $P(\mathbb Z)$. Center $Q$ over $\mathbb Q$ as $Q(h+W)=A W^3+B W+C$. The argument keeps the local root-of-unity choice in the model, then identifies primes where that choice is forced or belongs to a short list. [Problem 53 and the all-degree rational-preimage test](BOHR-POLYNOMIALS.md)

## An arithmetic Frobenius restriction after composition

Suppose $P(X)-m$ has roots in every $\mathbb Z_p$. The target $m=c$ is one individually decidable case. For other targets $(m-c)/a$ is a nonzero rational number that is a $d$-th power of an integral $p$-adic number for every $p$. Thus all its valuations are nonnegative multiples of $d$. Since $d$ is odd, $(m-c)/a=n^d$ with $n\in\mathbb Z$. A rational preimage of $m$ through $P$ is equivalent to a rational preimage of $n$ through $Q$. The existing finite test handles all missed targets with such a root. In the remaining branch $Q(X)-n$ is an irreducible cubic. Its splitting field $L$ over $\mathbb Q$ has Galois group $C_3$ or $S_3$.

Let $K=\mathbb Q(\zeta_d)$, with Galois group identified with $(\mathbb Z/d\mathbb Z)^\times$. Consider the automorphisms $u$ with $\gcd(u-1,d)=1$. This set is nonempty since $d$ is odd. Outside primes dividing $d$, an unramified Frobenius on $K$ in this set means that $\mathbb Q_p$ has no nontrivial $d$-th roots of unity. Indeed $d$-torsion of the unit group injects into $\mathbb F_p^\times$ for $p\nmid d$. Local solubility of $P(X)-m$ at such a prime forces $Q(x_p)=n$. Every $g\in\operatorname{Gal}(L/\mathbb Q)$ that can be paired with such a $u$ to form an element of $\operatorname{Gal}(LK/\mathbb Q)$ must therefore fix a cubic root. This follows by Chebotarev outside the finitely many bad primes of the fixed fiber. The pairing condition is exactly agreement on the intersection $L\cap K$.

- If $L\cap K=\mathbb Q$, take a 3-cycle and any allowable $u$ to obtain a contradiction.
- If $\operatorname{Gal}(L/\mathbb Q)=C_3$ and $L\subseteq K$, the order-three quotient character of the cyclotomic group is nontrivial on at least one prime-power factor. At each factor $q^e$, the allowable multipliers are the units outside $1\bmod q$, a fraction $(q-2)/(q-1)\ge 1/2$. The kernel of a nontrivial order-three character occupies only one third of that factor. Keeping the other factors fixed, the character therefore varies on the allowable multipliers and some allowable multiplier pairs with a 3-cycle. This is again impossible.
- If $\operatorname{Gal}(L/\mathbb Q)=S_3$, the only possible nontrivial intersection is its discriminant quadratic field. Its quadratic character on the cyclotomic group must be constant negative on the allowable multipliers, because any multiplier with positive sign would pair with a 3-cycle. A nontrivial component on a factor $q^e$ with $q\ge5$ cannot have constant sign on a set of size exceeding half that factor. Thus only the factor at 3 can contribute. On $(\mathbb Z/3^e\mathbb Z)^\times$ the unique quadratic character factors modulo 3. The discriminant quadratic field must be $\mathbb Q(\sqrt{-3})$, and this exception requires $3\mid d$.

In particular, the rootless exception reduces to a single square class of the discriminant. This argument uses the entire group of roots of unity of the outer power and applies to arbitrary odd $d$, including composite exponents.

## Effective finite enumeration

The discriminant condition gives an integer $y$ with $\operatorname{disc}(Q(X)-n)=-3y^2$. Its rational square-root formulation already implies integrality, since the square of a reduced denominator would have to divide 3. Centering the cubic as above gives
$$
\bigl(y-3A(C-n)\bigr)\bigl(y+3A(C-n)\bigr)=\tfrac43 A B^3.
$$
For $B\ne0$, the right side is a fixed nonzero rational. Multiply both factors by one fixed integer that clears their denominators, which exist uniformly because $n,y$ are integers. The two integer factors of the resulting nonzero constant give finitely many candidate $n$. For every integral candidate, apply the per-fiber local test to $P(X)-(a n^d+c)$ and test for an integer root. Test $m=c$ separately and use the all-degree rational-preimage procedure for the other branch. When $3\nmid d$, the exceptional square class cannot occur and the rootless enumeration is empty for every $Q$. This is an algorithm in the coefficients of the composition.

If $B=C=0$ then $P(X)=a A^d(X-h)^{3d}+c$. The exponent $3d$ is odd. At every prime a locally soluble target makes $(m-c)/(a A^d)$ a $(3d)$-th power in $\mathbb Q_p$. Its valuations, here allowed to be negative, imply that the rational number is a $(3d)$-th power in $\mathbb Q$. Again the rational-preimage criterion gives the answer. The difference-of-squares argument leaves $B=0$, $C\ne0$ and $3\mid d$. [Exact rational-preimage lift](BOHR-POLYNOMIALS.md)

## The shifted pure cubic

Suppose $B=0$, $C\ne0$ and $3\mid d$, and retain the rootless branch. Let $\zeta$ be a primitive cube root of unity, $F=\mathbb Q(\zeta)$, and set
$$
\gamma_j=(n\zeta^j-C)/A\qquad(j=0,1,2).
$$
The $\gamma_j$ are nonzero since a zero would give the excluded target $n=0$ or a rational root. Put $M=F(\sqrt[3]{\gamma_0},\sqrt[3]{\gamma_1},\sqrt[3]{\gamma_2})$. It is Galois over $\mathbb Q$, and $W=\operatorname{Gal}(M/F)$ is a vector space over $\mathbb F_3$. Under the Kummer pairing its dual is the span of the three cube classes. Denote their associated linear forms on $W$ by $L_0,L_1,L_2$. An element of $W$ fixes a root from branch $j$ exactly when $L_j=0$ on the element. [Kummer pairing](https://kskedlaya.org/cft/sec_Kummer_theory.html)

Write $d=3^e d'$, $3\nmid d'$, and let $K=\mathbb Q(\zeta_d)$. Choose Frobenius multipliers modulo $d$ with these conditions:

- The multiplier is $1\bmod3$, and for $e\ge2$ it is different from $1\bmod9$.
- At every prime $q\mid d'$ it is different from $1\bmod q$.

Outside finitely many primes, these multipliers give precisely the three cube roots of unity as the local $d$-th roots of unity. Therefore Chebotarev in $MK/\mathbb Q$ shows that every element of $W$ compatible with an allowable multiplier lies in $\ker L_0\cup\ker L_1\cup\ker L_2$. Conjugation over $\mathbb Q$ can exchange the last two branches, which leaves this union invariant.

To describe compatibility, let $E=M\cap K$. The quotient $\operatorname{Gal}(E/F)$ of $\operatorname{Gal}(K/F)$ is elementary abelian of exponent 3, since it is also a quotient of $W$. For $q\mid d'$ the factor $(\mathbb Z/q^f\mathbb Z)^\times$ is cyclic, so its image has size 1 or 3. In the latter case $q\equiv1\pmod3$, hence $q\ge7$. The fraction of that factor allowed by the condition modulo $q$ is $(q-2)/(q-1)>2/3$, so every coset of an order-three quotient is represented. Thus all allowed multipliers on the factors at $q\mid d'$ have image equal to their full combined image $S$, a subspace of $\operatorname{Gal}(E/F)$.

When $e=1$ this is already the entire quotient. For $e\ge2$, the factor fixing $\zeta$ at $3^e$ is cyclic. Its possible image is generated by one element $b$, and the allowed multipliers have images $b,2b$. If $b\in S$, their sums with $S$ again give the whole quotient. If $b\notin S$, the allowed image consists of the two nonzero cosets of $S$ and its pullback to $W$ is $\{\eta\ne0\}$ for a nonzero linear form $\eta$. The degree-three subextension of $K/F$ fixed by all factors at $q\mid d'$ and cut out by that form is $\mathbb Q(\zeta_9)$. Because $\mathbb Q(\zeta_9)=F(\sqrt[3]{\zeta})$, the Kummer class of $\zeta$ represents $\eta$ up to a nonzero scalar.

If all of $W$ is allowable, three proper kernels cannot cover $W$: each has size $|W|/3$ and all contain zero. Thus at least one of the $\gamma_j$ is a cube in $F$. The same possibility can occur when only $\eta\ne0$ is allowable. Assume all three forms are nonzero in that case. On the slice $\eta=1$, each kernel is empty or is an affine hyperplane occupying one third of the slice. The three kernels can cover the slice only by partitioning it into three nonempty parallel hyperplanes. Indeed two affine hyperplanes defined by independent linear forms meet. In particular the restrictions of $L_1$ and $L_0$ to $\ker\eta$ are nonzero and proportional. Applying Kummer duality yields a relation in $F^\times/F^{\times3}$ of the form
$$
[\gamma_1]=\epsilon[\gamma_0]+j[\zeta],\qquad
\epsilon\in\{1,-1\},\quad j\in\mathbb F_3.
\tag{1}
$$

If $\gamma_0$ is a cube in $F$, it is a rational cube since it is rational and $[F:\mathbb Q]=2$, so the cubic would have a rational preimage. If $\gamma_1$ or $\gamma_2$ is a cube then $\gamma_1$ is a cube, by conjugation. The other possibility is (1). Let $S_0$ consist of the finitely many primes of $F$ above 3 and those at which $A$ or $C$ is not a unit. At $\mathfrak q\notin S_0$ all $\gamma_j$ are integral, and $\gamma_0,\gamma_1$ cannot both have positive valuation: this would give $n=C$ and $n\zeta=C$ in the residue field with both $C$ and $\zeta-1$ units. Thus (1) implies all valuations of $\gamma_1$ outside $S_0$ are multiples of three. The same is automatic if $\gamma_1$ is a cube.

The Eisenstein integers are a principal ideal domain with finite unit group. There is therefore a finite computable list of $\kappa\in F^\times$, given by the units modulo cubes and valuations 0, 1 or 2 at primes in $S_0$, such that $\gamma_1=\kappa w^3$ for some $w\in F$. The denominators of $\gamma_1$ are uniformly bounded in terms of $A,C$. For each fixed $\kappa$, choose a positive integer $N$ so that $N^3\gamma_1/\kappa$ is integral for every integral $n$. Hence $Nw$ is integral as well. In the basis $1,\zeta$ put $w=(u+v\zeta)/N$, where $u,v\in\mathbb Z$. Let $\ell:F\to\mathbb Q$ be the coefficient of 1 in this basis. The equation $A\kappa w^3=n\zeta-C$ gives
$$
\ell\bigl(A\kappa (u+v\zeta)^3\bigr)=-N^3 C\ne0.
$$
Clearing denominators gives a binary cubic equation over $\mathbb Z$. The cubic form has three distinct linear factors over $\mathbb C$: it is a sum of nonzero multiples of the cubes of the two independent linear forms $u+v\zeta$ and $u+v\bar\zeta$, using the two conjugate embeddings to express $\ell$. For an irreducible form, apply an effective Thue solver. A reducible cubic has an integral linear factor after scaling. Its value divides a fixed nonzero integer on any solution. For each possible factor value, restricting to the corresponding line leaves a quadratic with nonzero leading coefficient, since the two remaining factors are distinct from the chosen factor. This also gives an effective finite list. Recover $n$ from the other coefficient in $A\kappa w^3+C$, check integrality, then apply the original all-prime and integer root tests. This completes the last case for odd powers of cubics. [Effective Thue equations](https://math.deweger.net/papers/%5B6%5DTzdW-Thue-JNumTh%5B1989%5D.pdf)

## Extension to shifted powers of odd prime degree

The shifted pure cubic argument extends to every $Q(X)=A(X-h)^\ell+C\in\mathbb Z[X]$ with odd prime $\ell$, still with arbitrary odd outer exponent $d$. The case $C=0$ is a single odd power and the valuation argument already applies. For $C\ne0$, center as before, replace $F$ by $\mathbb Q(\zeta_\ell)$, and use $\gamma_j=(n\zeta_\ell^j-C)/A$ for $0\le j<\ell$. Let $M$ adjoin the $\ell$-th roots of these entries over $F$, and use the cyclotomic field with conductor $\operatorname{lcm}(\ell,d)$. The group $W=\operatorname{Gal}(M/F)$ has exponent $\ell$. For an allowable cyclotomic multiplier impose splitting over $F$, nonidentity modulo each other prime dividing $d$, and nonidentity modulo $\ell^2$ when $\ell^2\mid d$. At an unramified prime so chosen there is one allowed branch if $\ell\nmid d$ and there are $\ell$ allowed branches if $\ell\mid d$.

For each other prime-power factor, a nontrivial image in the elementary abelian intersection quotient has order $\ell$. This requires $q\equiv1\pmod\ell$, so $q\ge2\ell+1$. Excluding $1\bmod q$ removes a fraction smaller than $1/\ell$, and thus excludes no entire coset of the quotient. The image from those factors is unrestricted. The factor at $\ell$ is treated as above: its image is trivial unless $\ell^2\mid d$, and the only possible compatibility restriction on $W$ excludes the kernel of the Kummer form for $\zeta_\ell$. If $\ell\nmid d$, there is no such restriction and the only permitted linear form $L_0$ must vanish on all of $W$. If $\ell\mid d$, the $\ell$ linear forms must cover all of $W$ or an affine slice $\eta=1$. In the first case some form vanishes. In the second, if none vanishes, disjointness and counting on the affine slice again force the restrictions of $L_0,L_1$ to $\ker\eta$ to be proportional. The same valuation argument then shows the valuations of $\gamma_1$ outside a fixed finite set are multiples of $\ell$. A vanishing form at $j\ne0$ yields the same conclusion by cyclotomic conjugation. A vanishing form at $j=0$ gives a rational root, since the degree $[F:\mathbb Q]=\ell-1$ is coprime to $\ell$.

For $\ell\ge5$, take norms of $\gamma_1$. The valuations of the resulting rational number outside the underlying finite set of rational primes are multiples of $\ell$. Thus it equals a member of a finite list of rational constants times an $\ell$-th power of a rational number of bounded denominator. On the other hand
$$
N_{F/\mathbb Q}(\gamma_1)=A^{-(\ell-1)}\frac{n^\ell-C^\ell}{n-C}.
$$
The right polynomial has $\ell-1$ distinct roots for $C\ne0$. Clearing the fixed denominators leads to finitely many superelliptic equations with a square-free polynomial of degree at least four, whose integral solutions are effectively computable by the classical bounds for superelliptic equations. Each possible integer $n$ is checked using the original local and global tests. The degree-three norm has only two distinct roots and needs the binary cubic step above. [Effective superelliptic bounds surveyed by Levin, §1](https://www.numdam.org/item/10.5802/jtnb.634.pdf#page=3)

The symbolic replay checks the discriminant identity and the worked cubic example's reduction modulo 3. The paper arguments supply the all-prime transport. These extensions remain pending independent expert review. [Replay script](verify_examples.py) · [Receipt](EXAMPLE-REPLAY.log)
