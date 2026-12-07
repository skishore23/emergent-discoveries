# Exact growth of dimension-invariant affine support rank

Fix an odd finite field K of characteristic p. Write m for the order of 2 in its prime subfield. For each width n index both sides of a matrix by all nonempty affine flats of F₂ⁿ. An empty intersection has entry zero. A nonempty intersection of dimension d has entry h_n(d), which may depend on n. Given an infinite Boolean sequence f, require h_n(d)≠0 exactly when f(d)=1. Let ρ_n be the minimum rank across these amplitude schedules.

For nonzero f, ρ_n is singly exponential exactly when f is periodic from dimension zero with period dividing m p^e for some e≥0. In that case let J be the least possible highest nonzero incidence coefficient index in an infinite amplitude schedule for f. Then ρ_n=Θ(2^((J+1)n)), with constants depending on the fixed predicate and field. If f has no such period, the nth root of ρ_n tends to infinity. The zero predicate has rank zero at every width. These are minima over the specified dimension-invariant kernels.

## Incidence coordinates

Let G(d,j)=[d choose j]₂ be the integer Gaussian binomial, zero for j>d, and C(d,j)=2^{d-j}G(d,j) for j≤d and zero otherwise. A d-flat contains exactly C(d,j) j-flats, by choosing a linear direction and one of its cosets. The square matrix Z[A,F]=[F⊆A] on nonempty flats is triangular with unit diagonal in a linear extension. The unique coefficients c_j defined by h_n(d)=Σ_{j≤d}C(d,j)c_j exist by unit triangularity. Then the actual kernel matrix is Z diag(c_dim F) Zᵀ, including the prescribed empty-intersection values. Its exact rank is the integer sum of C(n,j) over nonzero coefficients. Inconsistent equation records correspond to an optional all-zero row. In particular the finite-width minimum is a weighted cost over the valid amplitudes. It need not choose a smallest maximum index. For a width-three predicate accepting just dimension three, that index contributes only one flat.

## Period of incidence coordinates

Put q=2 in K and write d=ma+r and j=mb+s, where 0≤r,s<m. The Gaussian generating polynomial is ∏_{i<d}(1+q^i t)=Σ_j q^{j(j−1)/2}G(d,j)t^j. The identity follows by multiplying the last factor and comparing the resulting recursion with the Gaussian recurrence, or by the same identity first over the integer polynomial ring and then specialization. The factors in one complete block multiply to 1−(−t)^m, because the m powers of q are the distinct roots of x^m−1. The residual polynomial has degree r<m. Comparing the coefficient of t^{mb+s} gives

```
G(d,j) = binom(a,b) G(r,s)  in K.
```

The sign from b blocks is (−1)^{(m+1)b}. It cancels q raised to j(j−1)/2−s(s−1)/2. For odd m this exponent is a multiple of m. For even m it is (m/2)b(mb+2s−1), and q^{m/2}=−1. When s>r both sides vanish. The affine formula is consequently C(d,j)=2^{r-s} binom(a,b)G(r,s), using the field inverse when the exponent is negative. This remains valid for d<j by the zero factors.

In characteristic p, multiplying (1+t)^a by (1+t)^{p^e}=1+t^{p^e} preserves every coefficient of degree below p^e. Thus C(d,j) has period m p^e for every j<m p^e. For T=m p^e any prescribed first T entries have a unique expansion with j<T by triangularity, and this expansion repeats those entries exactly. This establishes existence for every admissible period by using Boolean amplitudes. For a represented eventually periodic input, compare its prefix to the backward extension of its repeating word, taking phase relative to the start of that word. Then the least word period must divide m p^e. A redundant prefix is allowed. The least period L, when admissible, can be tested in one block T=m p^{v_p(L)}. Since J<T is available, the least degree is obtained by minimizing over the finite amplitudes on this block.

## Lower bounds with moving high coefficients

Fix D≥0. Choose T=m p^e>D. If f has no permitted period, some f(d) differs from f(d+T), so the first W+1 entries for W=d+T cannot fit any degree at most D. In the periodic case, for any D<J choose T large enough to be both a permitted period of f and larger than D. Matching the first T entries by degrees at most D would match all entries, a contradiction. Thus W=T−1 is a finite obstruction in this case. Degree below zero fits only the zero predicate, so for J=0 use its first nonzero entry as a finite obstruction.

For every n≥W any matching kernel must have at least one active index j in [D+1,W], since higher indices have no effect on that prefix. The Gaussian count is at least 2^{j(n−j)} by taking graphs of linear maps from a fixed j-space to a complementary space. Each such direction has 2^{n−j} affine cosets, giving C(n,j)≥2^{(j+1)(n−j)}≥2^{(D+2)n−W(W+1)}. This lower bound holds uniformly over width-dependent amplitudes. Let D grow without bound in the nonperiodic case, or set D=J−1 in the periodic case. For the upper bound, counting ordered bases gives G(n,j)=O(2^{jn}) at fixed j, so C(n,j)=O(2^{(j+1)n}). One fixed degree-J schedule works for all widths. The coset factor accounts for the extra unit in the affine exponent relative to the count of linear subspaces.

## The field and the choice of amplitudes matter

Over F₇ take f(d)=[d mod 3≠0]. Degree zero cannot work. The first incidence column with j=1 gives the correct support and starts (0,1,6), so J=1. The Boolean schedule starts (0,1,1), forcing c₂=2. Since the Boolean schedule has period three, its degree is exactly two. The exponential bases are 4 and 8 respectively.

Take f(d)=[d mod 6≠0] in characteristic three. Normalize amplitudes by 2^{-d}, which rescales each incidence coefficient by 2^{-j} and changes no degree. In normalized incidence coordinates use G instead of C. For d=2a+r, the j=0,1,2 columns are 1,r,a in F₃. Degree at most one cannot see a. At degree two the even residues force a nonzero common slope in a, and the odd residues would then have a zero somewhere over F₃. Degree three permits the additional column ar. The schedule (1−r)a+r works, giving base 16 over F₃. Over F₉ choose α outside F₃. The schedule a+αr works and gives base 8. Both examples preserve the same native affine query semantics.

The pre-freeze review falsified the provisional exponent J. The always-accept predicate has the degree-zero schedule h(d)=2^d. At width three its optimum is eight, and the fixed-horizon argument gives base two. The provisional formula would have predicted constant rank. This example checks the affine coset term independently of the nontrivial residue examples.

## Original witnesses and matched control

For a fixed certified kernel the feature row of A contains the indicators of the active contained flats. The dual query row for H∩B multiplies those indicators by the corresponding incidence coefficients. Consequently a discarded row in the span of earlier retained rows cannot be the first accepting row. With b withdrawals use b+1 disjoint greedy layers. For any omitted nonzero feature row, an intact layer provides an earlier accepted survivor because at least one layer avoids all withdrawals. A zero feature row never accepts. The native equation solver obtains a point and a full kernel basis for the first kept accepting record. Independent replay enumerates points for guarded widths and verifies the exact original winner and complete affine solution set. Native deduplication with the same caching and b+1 copies per solution set remains a matched ordinary comparator. With the theorem in ordinary memory a specialist can compile the same kernel and use the same pruning proof. The asymptotic statements concern matrix rank and supply no standalone timing or architecture claim.
