# Exact capacity for guarded affine checksum exclusion

Let H be r by d over F_p and b a target. Assume 1 ≤ r < d < p, every r columns of H are independent, and b belongs to no span of r−1 columns. On the native records Hx=b, a query forbids at most one value on each coordinate. The exact maximum number of productive queries in an ordered menu is

```
K(d,r) = sum_{s=r}^d binom(d,s).
```

The same number is the worst-case minimum size of a native weighted representative subfamily. Weight ties are decided by original input index, and the retained record is the first original accepting index in this total order. For any independently guarded systems combined by conjunction on their Cartesian product, the exact result is the product of their K values. Apply the triangular/minimum-representative identity and product argument in [the archive interpretation](ARCHIVE-INTERPRETATION.md).

## Upper certificate

Write m=d−r and parameterize the affine solution set by m free coordinates. Each original coordinate is now an affine form in m variables. Encode acceptance by the product of x_i−q_i over the active coordinates, using the constant 1 for an inactive coordinate. This product is nonzero exactly when the native query accepts. The dimension of the span of all such functions bounds the rank of this support matrix and hence the size of any triangular minor.

The products involving up to r distinct coordinates lie among polynomials of total degree at most r in m variables. That space has dimension binom(m+r,r)=binom(d,r), by counting monomials including the constant. For each s>r the products of exactly s distinct coordinate forms add at most binom(d,s) dimensions. Expansion of the shifted factors uses only these unshifted products. Evaluation on the finite solution set can only reduce dimension. This proves the full upper bound, independently of the nondegenerate target condition. The same upper bound holds even for non-full-spark H, provided H has rank r. Large field size is needed in the lower construction below.

## Lower certificate and native lift

For each subset S of size at least r choose r columns in S as a basis. Fill those r coordinates with the unique representation of b in that basis. All are nonzero, since a zero coefficient would place b in the span of the other r−1 columns. Set coordinates outside S to zero. Insert the other coordinates of S one at a time. For the next column h let v represent h in the chosen basis. Assigning t to this coordinate updates the basis coefficients x to x−tv. Exclude t=0 and at most r other values, one for each nonzero v_i. Among 1 through r+1 at least one works and all these field values are distinct. Induction gives a native record supported exactly on S. The argument actually needs p>r+1, alongside the other guards. The admitted evaluation uses p>d.

Associate to S the query that forbids zero on S and is inactive elsewhere. This query accepts exactly records whose support contains S. List all supports in decreasing size, with an arbitrary fixed order within one size. An earlier distinct support cannot be contained in a later one. Each record therefore has its own query as first winner, and all K rows are necessary for the reversed cost order. This also makes the rank bound sharp for this particular support encoding. It does not make every encoding sharp.

## Construction cost and verification

With Gaussian solves performed as in the implementation, at most one initial solve and d−r direction solves are needed per output pair. Construction takes O(K d (r³+1)) field operations, counting scalar inversions as field operations, and O(Kd + rd) stored field labels including the output and input (temporary square matrices fit because r<d). Validation uses trial division up to sqrt(p) and O(binom(d,r) r³) field operations. Trial division is a reference implementation limitation in bit complexity. Modular inverses use the supplied interpreter's integer arithmetic. The constructor searches neither native records nor all query masks and returns actual channel labels. Native replay costs O(K²d + Krd) field/label work and checks every original equation and first-winner index. The proof, rather than replay alone, certifies upper optimality.

## Established mechanisms and scope of the inference

The relation-level identity gives a weighted interpretation of the established maximum triangular subpattern, uniquely restricted matching and Grundy covering formulations. The rank inequality, greedy weighted basis, direct product lower certificate and Kronecker upper bound are established methods. The episode's new inference is the exact affine checksum capacity under the stated guards, with a constructive sorted-support certificate matching an elementary polynomial dimension bound. The latter uses the standard space of products of linear forms, related to zonotopal algebra. Coordinator review found no identical affine optimum and lift in the reviewed sources. That search leaves external priority open.

- Golumbic, Hirst and Lewenstein, uniquely restricted matching. [Source](https://cris.biu.ac.il/en/publications/uniquely-restricted-matchings-4/)
- Triangular subpatterns and minimum rank. [Source](https://www.sciencedirect.com/science/article/pii/S0166218X07003708)
- Grundy covering and direct product lower bounds. [Covering](https://arxiv.org/abs/1601.07525) · [Products](https://arxiv.org/abs/1712.08780)
- Ordered support rank, the skew Hamming bound and products of linear forms. [Support rank](https://arxiv.org/html/2611.36181v1) · [Skew Hamming](https://arxiv.org/abs/2607.17261) · [Zonotopal algebra](https://arxiv.org/abs/0708.2632)

The proof transfers the archive's first-winner and minimum-representative mechanisms. It supplies no replacement for the original Latin class split, the Möbius rank-growth proofs, the cut/join lower bound, or integral transportation. No speedup over the strongest applicable control, economic advantage, or causal effect is claimed. The closed five-arm comparison remains tied in all three matched blocks.
