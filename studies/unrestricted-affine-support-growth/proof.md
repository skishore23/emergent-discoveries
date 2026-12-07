# The affine support-rank growth boundary without invariance

Fix an odd finite field K of size Q=p^a. Let f be a Boolean function on the nonnegative integers. In width n the rows and columns range over nonempty affine flats of F₂ⁿ. Declare an entry accepted when the two flats have nonempty intersection and f of its dimension is one. A support matrix M has an arbitrary nonzero entry at every accepted pair and zero elsewhere. Write rₙ for its minimum possible rank over K. Inconsistent binary systems may add zero rows or columns. Repeating a solution set as an original record does not affect the global minimum since one may copy its row and column in an attaining matrix.

For nonzero f the sequence rₙ has bounded nth roots if and only if f is periodic from zero with period dividing m p^e for some e≥0, where m is the order of 2 in Fₚ. For every other f, rₙ^(1/n) tends to infinity. For the zero predicate all ranks are zero. Support matrices may vary with width and need satisfy no symmetry, equivariance or incidence representation.

## Power and the literal rank

Let B be the literal zero-one matrix. Fermat's identity gives B=M^{∘(Q−1)}, where the circle denotes entrywise power, including zero mapping to zero. A rank-r factorization writes each entry as Σᵢ uᵢ(x)vᵢ(y). Its entrywise kth power has rank at most binom(r+k−1,k) for r≥1, by expanding in the monomials of degree k. Each monomial separately factors into one row-indexed factor and one column-indexed factor.

The sharper bound follows by writing Q−1=(p−1)Σ_{i=0}^{a−1}p^i. Each Frobenius twist M^{∘p^i} has rank r since Frobenius is a field automorphism and acts on minors. Take the entrywise (p−1)st power of each twist and multiply the resulting matrices entrywise. An entrywise product of rank-s and rank-t matrices has rank at most st by expanding both matrices into rank-one terms and multiplying pairwise. Thus

    rank_K B ≤ binom(r+p−2,p−1)^a ≤ (r+p−2)^{a(p−1)}.

For r=0 the indicator rank is zero. The direct Q−1st power bound is valid too. All estimates apply to each unrestricted matrix individually and therefore to its minimum rank.

Write C(d,j)=2^(d−j)[d choose j]₂ for j≤d and zero otherwise. This counts j-flats inside a d-flat. Solve b_d=f(d)=Σ_{j≤d} C(d,j)c_j in Fₚ by ascending dimension. The containment matrix Z has unit triangular form after ordering flats by dimension, since containment at equal dimension forces equality. Then B=Z diag(c_dim F) Zᵀ, including empty intersections which contain no flats. Hence Rₙ=rank_K B=Σ_{j:c_j≠0}C(n,j). The prime-field entries and their nonzero status stay the same under every extension of Fₚ. The smallest accepted dimension k gives a diagonal minor indexed by all k-flats, so rₙ≥C(n,k) whenever k≤n. Taking the larger of this bound and the integer inverse of the power bound yields the finite lower certificate. Any dimension-invariant admissible amplitude schedule supplies an upper bound by the same containment factorization.

## Why fixed fields give a dichotomy

For T=m p^e and j<T the column C(d,j) mod p is periodic with period T. In detail, set d=ma+r and j=mb+s with r,s<m, temporarily using a and b for the quotients. The generating polynomial for Gaussian binomials groups into blocks of m factors at q=2 mod p. Each block is 1−(−t)^m. Comparing coefficients yields G(d,j)=binom(a,b)G(r,s), with the block sign cancelled by the Gaussian coefficient's q^{j(j−1)/2} factor. Multiplication by 2^(d−j) gives C(d,j)=2^(r−s)binom(a,b)G(r,s). Incrementing a by p^e preserves binom(a,b) mod p for b<p^e since (1+t)^{p^e}=1+t^{p^e}. The checked derivation including the even-m sign is in the archived affine-period proof.

If f has a permitted period, choose T to be such a period. Unit triangularity gives coefficients for the first T values using j<T. Periodicity gives the literal indicator at every dimension with the same coefficients. For a fixed j, C(n,j)=O(2^((j+1)n)) by counting ordered bases and multiplying by the number of cosets. This gives a singly exponential upper bound even for the literal matrix.

If f has no permitted period, the infinite sequence of Boolean incidence coefficients has unbounded active indices. Any finite highest index D would imply periodicity by taking a T>D. Equivalently, for any D≥0 choose a T>D and a native mismatch f(d)≠f(d+T). In the prefix ending at W=d+T some c_j with D<j≤W must be nonzero. For n≥j, graphs of maps from a fixed j-space to its complement and all their cosets give C(n,j)≥2^((j+1)(n−j)). Thus for every fixed active j,

    rₙ ≥ 2^((j+1)(n−j)/(a(p−1))) − (p−2).

Taking nth roots and then choosing arbitrarily large fixed active j gives the stated divergence. The fixed-field assumption keeps the power-bound exponent constant. The proof uses the rank of the single literal matrix and imposes no condition on how the putative low-rank matrices were obtained.

## Separation and counterexamples

For f(d)=[d=0], the literal coefficients are c_j=(−1)^j 2^{j(j+1)/2}. Indeed C(d,j) times this expression equals 2^d times (−1)^j 2^{j(j−1)/2}G(d,j), and the sum is 2^d∏_{i<d}(1−2^i), zero for d>0 and one at d=0. In any odd characteristic all coefficients are nonzero. At n=4 their counts are 16, 120, 140, 30, 1, totaling 307. Over F₃ the power bound forces r≥25 since binom(25,2)=300<307≤binom(26,2). The point diagonal forces 16. For all n, choosing j=floor(n/2) gives log₂(Rₙ)≥floor(n²/4). Consequently over a fixed odd characteristic p, any family attaining ranks at most A^n for a fixed A>1 must have extension degrees aₙ=Ω(n), hence field sizes p^{Ω(n)}. This follows directly from the finite power inequality with a=aₙ and does not assert such an encoding exists.

At n=1 with the same predicate, order the two points first and the line last. The matrix with rows (1,0,1), (0,1,1), (1,−1,0) has the native support, is asymmetric, has rank two, and attains the point diagonal bound. Every invariant matrix has the same nonzero value h on the six accepted entries. Its determinant is −2h³, so the best invariant rank is three. This is a finite-width separation for every odd field. It does not determine an asymptotic exponent for any periodic mask.

An empty joint solution set always rejects, even when dimension zero is accepted. If a written eventually periodic description has a prefix incompatible with the backward repetition of its tail, the whole predicate lacks a period from zero. For example the singleton predicate agrees with a zero-tail rule at every dimension after zero and nevertheless has superexponential fixed-field rank. A long finite prefix that agrees with a permitted periodic rule can always be followed by an isolated violation and an eventually constant tail, so the asymptotic predicate must be supplied separately from a through-width mask.

## Scope and native reconstruction

Original equation masks are reduced over F₂. Combining record, common and continuation equations gives either inconsistency or a free-variable parametrization, directly yielding an original point and full kernel basis. The native ordered scan skips withdrawn IDs and returns the earliest matching record. For replay, an independent point listing evaluates every original equation on every guarded point and validates the entire returned affine set. Rank verification at small widths enumerates affine flats as native point sets and computes the literal matrix by intersections, then uses direct elimination. The two controls answer the same original inputs and can use the same mathematical proof. This artifact establishes a representation bound and native semantics, with external priority, general periodic exponents, operational gains and causal advantage open.
