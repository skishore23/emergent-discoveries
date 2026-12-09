# Conjecture: Affine output bins lose density on arbitrary domains

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

Take native pentagon labels and an inverse bin relation \(X_1=Y_1+Y_2,\ X_2=Y_2\) over \(\mathbb F_5\). The sender chooses actual output positions inside the two specified bins. In the bin window \(Y_1,Y_2\in\{0,1\}\), the receiver would infer first source labels \(0,1,1,2\) from the four bin words. Labels 0 and 2 distinguish in the native pentagon, while the window confines both output coordinates to confusable arcs. Thus at least one of the four bin words must be absent. This counts original words and allows arbitrary positions inside each occupied bin.

## Checked statements

Fix prime \(p\) and \(2\le q<p/2\). Let \(D\) be any subset of the native width-\(n\) alphabet \(\mathbb F_p^n\). Native words distinguish when at least one coordinate has cyclic distance at least \(q\). The chart must place every such pair at circular distance strictly above \(q/p\) in at least one output. Each output's half-open bin is given by an ambient affine map \(b+Lx\) into \(\mathbb F_p^m\), and the real offset within each bin may depend on the whole word. Set \(K=160p^3\). The checked rectangular bound is
\[
   |D|^{2K} p^n q^{Km}\le p^{K(n+m)}q^{Kn}.
\]
For square invertible bins the proof checks the stronger \(|D|^K p^n\le p^{Kn}\). At fixed \(p,q\) and \(m=n+o(n)\), the rectangular theorem implies density at most \(p^{-n/(2K)+o(n)}\). [Literal Lean specification](formal/ArbitraryAffineSpec.lean) · [Generated claims](formal/CLAIM.txt)

The matrix step finds the largest two invertible disjoint-column minors with common rows. If they are large, two independent interval blocks force a convolution loss in every product window. If they are small, pivot elimination leaves a one-nonzero-per-row matrix up to a low-rank correction. Fixing the correction and the unmatched coordinates reduces the original chart to the matched-bin dilation. The rectangular argument treats a singular bin fiber as a native clique, then selects independent bin forms and completes the chart while keeping its selected real output positions. [Exact checked assembly](formal/ArbitraryAffineProof.lean)

The earlier affine-domain proof needed complete affine cycles in the original retained set. The present domain may be any subset, including a set missing those cycles. The output bins still have an affine guard. Arbitrary nonlinear charts are allowed in the original left-continuity question, which remains open. [Earlier affine-domain draft](https://github.com/skishore23/emergent-discoveries/pull/28) · [Original graph-limit problem](https://arxiv.org/html/2404.16763v2#S7)

## Reproduction

The statement was independently reviewed and pinned before proof development. A clean independent run rebuilt all 18 modules with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, checked both axiom lists and used `leanchecker` for each compiled module. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

```sh
./formal/replay_lean.sh /path/to/mathlib /path/to/lean/bin
```

The Mathlib checkout needs its compiled dependency cache. [Independent replay](formal/FULL-REPLAY.log) · [Scope review](formal/SCOPE-REVIEW.md) · [Post-build review](formal/POST-BUILD-REVIEW.md)
