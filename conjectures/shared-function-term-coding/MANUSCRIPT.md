# Near-Perfect Recovery and Optimal Rényi Entropy in Shared-Function Term Coding

> **Research manuscript for review.** The general statements below are
> conjecture-track claims with proposed proofs. The formal replay covers the
> guarded unique-recovery lemma for the original reciprocal table. This
> revision incorporates an independent mathematical review. Full formal
> verification and publication priority remain pending.

## 1. Model and worked example

Let $A$ have $n$ symbols and take $r$ ordered row variables $x$ and
$k$ ordered column variables $y$. For one table $f:A^2\to A$, write
$T_f(x,y)_{ij}=f(x_i,y_j)$. All repeated input values are legal.
Let $D_{n;r,k}=\max_f|\operatorname{im} T_f|$. This is the original
four-term example at $r=k=2$. The unconstrained input ceiling is $n^{r+k}$.

Write $f(x,y)=xy+x^{-1}$ over a finite field with $0^{-1}=0$.
The modified reciprocal table uses $g(0,y)=y$ and $g(x,y)=f(x,y)$
for $x\ne0$. The published quadratic is $h(x,y)=(x-y)^2+x+y$.

Take $(x_1,x_2,y_1,y_2)=(1,2,2,3)$ over $\mathbb F_{11}$. Each
device knows its own pair and uses the same table. The receiver knows
the table and which device sent each symbol. The modified reciprocal
table sends $(3,4,10,1)$ in row-major order. Its columns $(3,10)$ and
$(4,1)$ give slope $2$ and intercept $4$. The only two row pairs
involving zero at that slope have intercepts $6$ and $7$. The
nonzero row pair is therefore determined by $x_1=(2^{-1}-2)/4=1$
and $x_2=2x_1=2$. Inverting the first row gives $y_1=2,y_2=3$.
The published quadratic sends $(4,8,4,6)$ for both the original
input and $(3,10,7,4)$. Literal enumeration confirms both conclusions.
[Reproduction](reproduction/README.md) ·
[Published quadratic](https://arxiv.org/html/1012.5224v3#S6)

### Exact size of the reciprocal construction

Let $A=K=\mathbb F_q$ and put $f(x,y)=xy+x^{-1}$ with $0^{-1}=0$.
Let $t=|\{z\in K:z^2=1\}|$, so $t=1$ in characteristic two and $t=2$
otherwise. Put
$$
W_r=\sum_{s=1}^{r}\binom rs t^{s-1}=\frac{(1+t)^r-1}{t},\qquad
L_r=q^r-1-(q-2)W_r .
$$
Then
$$
|\operatorname{im}T_f|=q^r+L_r(q^k-q).
$$

For fixed $x\ne0$, the vector of outputs in a column traces the affine
line $\ell_x=x^{-1}+Kx$, with inverse coordinatewise. All ordered lists of
$k$ points on that line are attainable since $y_j$ varies independently.
The vector $x=0$ gives only a constant list. A list with two distinct
points determines its affine line, and each line contributes $q^k-q$
nonconstant lists. There are $q^r$ constant lists in total because
coordinatewise inversion at $y=0$ is a permutation.

If $\ell_x=\ell_{x'}$ for two nonzero vectors, their directions coincide
and $x'=\lambda x$ with $\lambda\ne0$. The converse holds exactly when
$(\lambda^{-1}-1)x^{-1}\in Kx$. For $\lambda=1$ this is automatic. For
$\lambda\ne1$ it holds precisely when all nonzero coordinates of $x$
have a common square. With $s$ nonzero positions, a direction of this
exceptional kind has a unique representative whose first nonzero entry
is $1$, and the remaining $s-1$ nonzero entries are square roots of $1$.
This counts $W_r$ exceptional directions. Each loses $q-2$ lines by
collapsing its $q-1$ nonzero vectors into a single line. Every other
direction preserves all its lines. This proves the formula and classifies
all nonconstant output fibers. Exceptional directions have fiber size
$q-1$ and other directions have fiber size one. In the binary field
every direction is exceptional and those numerical sizes coincide.

### Original-input recovery

For a nonconstant output on a nonexceptional line, choose two distinct
columns and two nonzero row coordinates with unequal squares. Let their
submatrix be $\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)$.
Compute $m=(d-c)/(b-a)$ and $e=c-ma$. These are $x_2/x_1$ and
$(m^{-1}-m)/x_1$, using $x_1,x_2$ for the chosen rows. Since $m\ne\pm1$,
recover $x_1=(m^{-1}-m)/e$. Recover every $y_j$ by inverting the chosen
row and then every $x_i$ by dividing its output difference by the
two chosen columns' recovered input difference. In a competing preimage,
the nonzero output differences force nonzero inputs in the selected rows
and unequal inputs in the selected columns. The observed slope forces
unequal squares in those two rows. The reconstruction therefore applies
to every competing preimage. The Lean result checks the four-term statement against
an unrestricted second preimage. [Statement](reproduction/RelaySpec.lean) · [Proof](reproduction/RelayProof.lean)

### A sharp count with prescribed slopes in characteristic two

Consider the class $g(x,y)=a(x)y+b(x)$ with $a$ a permutation of $K$
and $b$ arbitrary. Relabel the row alphabet by $a$, preserving the image
exactly, so $g(x,y)=xy+b(x)$. There are again at most $q^r$ constant
outputs, and each distinct line for a nonzero row vector contributes
$q^k-q$ others. For each nonempty support $S\subseteq\{1,\ldots,r\}$,
take vectors that are constant nonzero on $S$ and zero elsewhere. All
$q-1$ such vectors yield the same line: its coordinates off $S$ equal
$b(0)$, and those on $S$ equal a common field element running over $K$.
The $2^r-1$ support classes are disjoint. This bounds the line count by
$q^r-1-(q-2)(2^r-1)$. In characteristic two this equals $L_r$ for the
reciprocal table, which also realizes all constant outputs. Hence the
construction is optimal within this class, for every $r,k\ge2$ in
characteristic two. The unrestricted four-symbol optimum shows a strict
gap between the prescribed-slope class and arbitrary shared tables.

### Universal obstruction and the density law

Inputs with all rows equal form a set of size $n^{k+1}$, and those with all
columns equal form a set of size $n^{r+1}$. Their intersection has size
$n^2$. If $f$ uses $h\le n$ distinct symbols, the union of the two
corresponding output *shapes* contains at most $h^k+h^r-h$ tuples.
This is bounded by $n^k+n^r-n$. Thus
$$
n^{r+k}-D_{n;r,k}\ \ge\
n^{k+1}+n^{r+1}-n^2-n^k-n^r+n.
$$
This specializes to Riis–Gadouleau's Proposition 9 for the four-term relay.
In the other direction the exact construction gives
$$
q^{r+k}-D_{q;r,k}\ \le\
q^{r+1}-q^r + [1+(q-2)W_r](q^k-q).
$$
For fixed $r>k$, both bounds have leading term $q^{r+1}$ with
coefficient one. For $k>r$
transpose the entire construction, using the one table \(f^\mathsf{T}(x,y)
=f(y,x)\). For $r=k=2$, the deficit is at least
$2q^3-O(q^2)$ and at most $4q^3+O(q^2)$ in characteristic two or
$5q^3+O(q^2)$ otherwise. The [trace-shift construction](TRACE-SHIFT.md) improves the
characteristic-two upper coefficient to three. The sharp square leading
coefficient remains open.

For each sufficiently large $n$, embed a prime field of order
$p\in[n-n^{0.525},n]$ and extend the table arbitrarily elsewhere. This
gives $D_{n;2,2}\ge p^4-O(p^3)$, hence
$1-D_{n;2,2}/n^4=O(n^{-0.475})$ using the cited short-interval theorem.
The embedding proves an image-size bound. Without a specified extension
it supplies only injection on the good inputs inside the embedded field,
since extra inputs may collide with them. Even over a field, the $q^2$
inputs with both row values zero in the four-term construction all map to
the all-zero output. This distinguishes density and typical recoverability
from a worst-case recovery guarantee. [Short-interval theorem](https://doi.org/10.1112/plms/83.3.532) ·
[Original finite-alphabet obstruction](https://arxiv.org/html/1012.5224v3#S6)

Allowing a separate table at each position lets the four cells of the
upper-left square project the four different inputs, and the remaining rows and columns
can expose their inputs in the first column and row. The resulting image
has size $n^{r+k}$ at every $n$. Shared scalar-affine rules
$g(x,y)=a x+b y+c$ lose a full power: the image has at most $n^{r+k-1}$
over a field, because the first row and column determine the outputs by the
rectangle difference identity, and ordinary addition attains the bound.
The reciprocal construction uses one table while recovering almost every
input in large alphabets. Its relevance is to equally programmed encoders
whose different local positions cannot select separate rules.

## 2. Joint recovery and entropy for the four-term relay

The reciprocal table has a constant row at zero. With both row inputs
zero, every ordered pair of column inputs produces four zeros, giving
at least $q^2$ preimages. Replace that row by $f(0,y)=y$ and leave
all other rows $f(x,y)=xy+x^{-1}$. The receiver in both cases knows
the table and sees only the four symbols in their original positions.
The modified table retains singleton density tending to one and caps
the largest fiber at $O(q)$.

### Counting large fibers

Every row is now a permutation. With two different column output vectors,
their line in $K^2$ determines its slope $m$ and intercept $e$, and any
given ordered row pair accounting for that line has exactly one pair of column
inputs producing the output. For nonzero rows with $m\ne\pm1$,
$e=(m^{-1}-m)/x_1$ uniquely identifies the row pair, as in the first
construction. At any fixed slope at most two additional row pairs use a zero
row, one for each position, apart from $(0,0)$ which has slope one. Thus
at slopes other than $\pm1$ all fibers have size at most three.

At slope one the only nonzero row pairs are identical and have intercept zero.
At slope minus one they again have intercept zero, since $m^{-1}-m=0$.
Each of these two slopes has at most two extra lines from pairs using zero,
so together they give at most six lines. Any of these lines has at most
$q+2$ ordered row pairs, and contributes at most $q^2-q$ nonconstant
outputs. In characteristic two the two exceptional slopes coincide and this
bound still holds.

For identical output columns there are at most $q^2$ possible outputs.
For a fixed input column $y$ and an observed symbol $u$, at most three
row inputs satisfy $f(x,y)=u$. Nonzero ones solve
$yx^2-ux+1=0$, and zero adds at most one. Because each row is a
permutation, equality of output columns forces the two input columns equal.
For each $y$, there are at most nine ordered row pairs producing the
specified identical columns. Consequently the maximum fiber is at most
$9q$, and at most $7q^2$ outputs have fibers larger than three.

The reciprocal construction with its original zero row has at least $q^4-5q^3$ globally unique inputs
by the distinct-column, nonzero nonopposite-row guard. All these inputs
avoid the modified row. At most $(2q-1)q^2$ altered inputs can collide
with their outputs, so at least $q^4-7q^3$ inputs remain globally unique.

### Arbitrary alphabets and the entropy law

Take a prime field $K$ of order $q\ge n$ with $q-n=O(n^{0.525})$.
Use the short-interval theorem at $n+2n^{0.525}$ for all sufficiently
large $n$. Choose $A\subset K$ of size $n$. Use the modified table on
$A^2$, followed by a map to $A$ that fixes $A$ and assigns the $q-n$
extra symbols to distinct colors of $A$. This is still one shared table.
Each output quadruple has at most sixteen antecedent field quadruples, so
new fibers have size at most $144q$. If the new fiber size exceeds 48
it includes at least one original fiber larger than three, and there are at
most $7q^2$ such outputs. To preserve a singleton, keep its input in $A^4$
and exclude outputs using the at most $2(q-n)$ colors involved in merges.
These exclusions cost at most $12(q-n)q^3$ singletons, by union bounds
over the four input and four output coordinates. Therefore the singleton
fraction tends to one over arbitrary alphabet sizes.
[Prime interval bound](https://doi.org/10.1112/plms/83.3.532)

For a relay on $n\ge2$ symbols, sample uniformly from the $n^4$
ordered inputs. If $b_z$ is the size of output fiber $z$, its probability
is $b_z/n^4$. Divide entropy by $\log n$. For any fixed $\alpha>1$, the restricted and compressed construction
above has
$$
\sum_z b_z^\alpha=O_\alpha(n^4+n^{2+\alpha}).
$$
Indeed, fibers at most 48 cost at most $48^{\alpha-1}n^4$ in total.
The at most $7q^2$ larger fibers cost at most $7q^2(144q)^\alpha$.
The reverse lower bound holds for every shared table: the total number
of inputs is $n^4$, and the $n^3$ inputs with equal rows concentrate in
at most $n^2$ outputs, so convexity gives a moment of at least
$n^{2+\alpha}$. The same concentration gives a maximum fiber at least $n$.

For every fixed order, the normalized Rényi entropy of this construction
tends to $4$ for $0\le\alpha\le2$, to
$(3\alpha-2)/(\alpha-1)$ for $2<\alpha<\infty$, and to $3$ for min-entropy.
For the low orders use monotonicity from order two and the common input
ceiling of four alphabet units. Riis and Gadouleau already give these
optimal entropy exponents along odd primes with their quadratic. Its
singleton fraction $3p(p-1)^2/p^4$ tends to zero. The conjectured contribution of this draft is the simultaneous construction
with almost every input uniquely decodable, with quantitative bounds for
all alphabet sizes. The finite experiments
check explicit consequences of the asymptotic proof.
[Prior optimal entropy rates and singleton count](https://arxiv.org/html/1012.5224v3#S6) ·
[Literal replay](reproduction/verify_fiber_tails.py) · [Fiber histograms](reproduction/evidence/fiber-tails.json)

## 3. Exact small-alphabet replay

Both exhaustions give $D_2=10$, $D_3=51$, and $D_4=162$.

| Alphabet size | Maximum image | Row-major cover | Column-major cover |
| ---: | ---: | ---: | ---: |
| 2 | 10 | 6 | 7 |
| 3 | 51 | 710 | 1,415 |
| 4 | 162 | 7,493,397 | 26,212,971 |

One maximizing four-symbol table has rows $0011$, $0223$, $1230$,
and $2313$. The second search found a different maximizing table.
Riis poses this exact image-maximization problem and gives $D_2=10$
and $D_3=51$ in §8.4. The two exhaustions here establish $D_4=162$.
The value 162 was an internal candidate before these checks. Its publication
priority remains unconfirmed. Each cover size counts scored tables and may
include multiple members of an orbit.
[Riis, first version §8.4](https://arxiv.org/html/2601.16614v1#S8.SS4) ·
[Finite receipts](reproduction/evidence/relay-verification.json)

Row and column permutations are independent input-variable
reparameterizations here, even though the underlying alphabet is the same.
Each induces a bijection on the four-input domain. A global color
permutation bijects the four outputs. In each orbit the first row-major table
is necessarily lexicographically sorted by rows and by columns and labels
colors by order of first use. Violating any condition gives a strictly
smaller orbit member by a single allowed transformation. The first program
enumerates every table satisfying those necessary conditions, possibly
several per orbit. It computes the union of squares of paired-column sets.

The second program keeps all row orders available. It chooses the first
column-major word under column permutations and output renaming, which
must have lexicographically sorted columns and normalized first occurrences.
It visits every table with those properties and tallies the literal
four-entry tuples directly. Neither program prunes based on an anticipated
optimum. A separate verifier reads both displayed witnesses and evaluates
the original map over every ordered quadruple, including repeated inputs.
[First search](reproduction/relay_exact.cpp) · [Second search](reproduction/relay_replay.cpp) ·
[Witness verifier](reproduction/verify_relay.py)

The unrestricted five-symbol maximum is $D_5=401$. Complete orbit
searches certify the upper bound, and a literal replay checks the witness.
The restricted maximum is 365 when every row is a permutation.
[Exact five-symbol certificate](EXACT-D5.md) ·
[Permutation-row evidence](FIVE-SYMBOL-RELAY.md)

## 4. Relationship to earlier work

Riis and Gadouleau give the original shared relay, the finite
degree-four ceiling, and a prime-field quadratic that attains the
optimal normalized Rényi limits. That quadratic gives a singleton
fraction of order $1/q$, although the optimal one-to-one dispersion
*exponent* is already known to be four. The question here is the
stronger density of uniquely recoverable inputs for a single table
that also attains every optimal entropy exponent. Their larger
$\Gamma_k$ family changes the shared function's arity. The complete
rectangular family here uses a binary function throughout.
[Riis and Gadouleau, §VI](https://arxiv.org/html/1012.5224v3#S6) ·
[Published article](https://doi.org/10.1016/j.ic.2019.03.004)

Later work distinguishes term-cut exponents from exact finite
dispersion and studies how algebraic presentation changes capacity.
The rectangular problem here fixes the argument positions and the
shared table in the original semantics. The claimed leading deficit
for unequal sides is over finite fields, and the square leading
coefficient remains open. The source comparison establishes shared-relay antecedents, including
the finite image bound and earlier optimal entropy rates. Priority for
the exact rectangular formulas and the simultaneous singleton-density
and entropy construction remains open.
[Term-coding sandwich and presentation dependence](https://arxiv.org/abs/2601.16614v2) ·
[Exact and asymptotic decision problems](https://arxiv.org/abs/2602.08110v2)
