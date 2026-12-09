# Conjecture: Quadratic inverse charts at prime rational boundaries

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

Take the pentagon boundary \(p=5,q=2\). A decoder reading three bin labels \(y\) returns \(c(y)=(y_1+y_2y_3,y_2,y_3)\) over \(\mathbb F_5\). The bin words \(000\) and \(111\) would decode to \(000\) and \(211\). The original first digits distinguish this pair, since their cyclic distance is two. The two bin labels on each output axis lie in the same two-bin arc, so no offsets within those bins can produce circular distance strictly above \(2/5\). A valid chart using this decoder must omit at least one of these bin words.

## The theorem

Fix a prime \(p\) and an integer \(q\) with \(2\le q<p/2\). There is an integer \(L\ge1\), depending only on \(p,q\), such that the following holds for all natural dimensions \(n,m\) satisfying \(Lm\le (L+1)n\). Take any retained domain \(D\subseteq\mathbb F_p^n\). For every \(x\in D\), choose bin labels \(b(x)\in\mathbb F_p^m\) and offsets \(o_j(x)\in[0,1/p)\), giving actual circular positions \(\operatorname{val}(b_j(x))/p+o_j(x)\). Require that every pair with cyclic distance at least \(q\) on some original input axis have circular distance strictly above \(q/p\) on some actual output axis.

Suppose an ambient map \(c(y)=Q(y,y)+M(y)+a\), with \(Q\) bilinear and \(M\) linear, satisfies \(c(b(x))=x\) for every retained word. Then
\[
|D|^L\,2^n\le p^{Ln}.
\]

The inverse can contain all mixed quadratic terms. Its left-inverse property gives injectivity of \(b\) on \(D\). The chart and offsets can depend on the whole word. The result implies a uniform exponential density loss in a positive linear band around equal width. [Declaration generated from Lean](formal/CLAIM.txt)

## Proof and scope

Draw two bin words from a shared cyclic product window. Density makes simultaneous occupancy likely, while occupancy forces every native input difference into a fixed \((2q-1)\)-set. Conditional on the bin difference, the derivative of the quadratic decoder is affine in the uniform base word. Projecting onto independent literal input coordinates bounds the probability of this required difference event in terms of the derivative rank. Finite convolution transfers the bound to uniform difference words.

Finite rank compression finds a large occupied slice on which the inverse is affine. The proof uses a counting argument for low-rank directions and successively compresses the matrix pencil through a maximum-rank map. Selecting original input rows and output columns, and fixing the complementary bins, yields a literal strict affine square chart with its original offsets. The checked affine square obstruction supplies the final bound. The finite rank argument is included in the Lean sources. Its paper antecedents include Lampert's trilinear rank methods and the compression method of Haramaty and Shpilka. [Affine theorem](../arbitrary-domain-affine-bins/README.md) · [Lampert](https://doi.org/10.19086/da.145198) · [Haramaty and Shpilka](https://arxiv.org/abs/0908.2853)

Problem 7.1 of de Boer, Buys and Zuiddam asks about left continuity in asymptotic spectrum distance. Their general circular maps can have arbitrary bin assignments and may lack quadratic inverse descriptions. The unrestricted question remains open. [Original Problem 7.1](https://arxiv.org/html/2404.16763v2#S7)

## Replay

Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From this study directory, with the pinned Mathlib dependency artifacts available, run

```sh
./formal/replay_lean.sh /path/to/mathlib /path/to/lean/bin ../arbitrary-domain-affine-bins/formal
```

The script compiles all 40 dependency and proof modules from source, checks that the theorem uses only `propext`, `Classical.choice` and `Quot.sound`, replays each module with `leanchecker`, and compares the freshly generated declaration with the stored claim. [Scope review](formal/SCOPE-REVIEW.md) · [Independent replay](formal/FULL-REPLAY.log)
