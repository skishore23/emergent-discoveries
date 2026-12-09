# Conjecture: Affine domains require extra output bins at prime rational boundaries

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

At the pentagon boundary, consider the entire native input \(\mathbb F_5\) and a single output bin given by the input label. The sender may select an arbitrary real offset inside each bin. The receiver needs to distinguish the pairs in the native cycle \(0,2,4,1,3,0\). No second output can witness these pairs. Each step goes forward by two bins and needs its offset to grow strictly. The last step returns to the first label, which makes the inequalities impossible. In larger charts the proof selects many directions whose bin image has just one threshold coordinate or none.

## Checked theorem

Let \(p\) be prime, \(2\le q<p/2\), and take the entire native affine domain \(x_0+V\subseteq\mathbb F_p^n\) of dimension \(d\). A pair must be separated at cyclic distance strictly above \(q/p\) in some output whenever it has native cyclic distance at least \(q\) in some input. The position in each output lies in the half-open bin specified by an affine map to \(\mathbb F_p^m\). The position within that bin may depend on the whole word. Then
\[
 d\le m,\qquad m\le 4pq(m-d).
\]

The finite theorem is `PrimeAffine.affine_width_bound`. It uses the checked matrix bound `PrimeAffine.matrix_bound`, which applies to a pair of linear maps with trivial common kernel and a one-coordinate threshold hypothesis. The proof constructs disjoint families of syndrome representatives and uses Cauchy–Davenport plus a rank estimate for translated lifts. The paper gives the sharper coefficient \(q(\log_{3/2}p+\log_2p)\). [Pinned specification](formal/PrimeAffineSpec.lean) · [Generated claims](formal/CLAIM.txt) · [Paper proof](proof.md)

In the native problem this forces a positive linear redundancy for every fixed \(p,q\), even with arbitrary joint affine mixing and nonlocal offsets. The reference class includes, and is larger than, coordinate-aligned assignments. The unrestricted question allows arbitrary induced domains and arbitrary nonlinear output bin maps. The finite affine theorem leaves it open. [Original question and circle-graph equivalence](https://arxiv.org/html/2404.16763v2#S4.SS4) · [Open problem](https://arxiv.org/html/2404.16763v2#S7)

## Replay

The original statement was reviewed and pinned before proof development. The independent build used Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both theorem axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. The build generated the claim from the checked declarations and separately replayed all twelve proof and specification modules through `leanchecker`.

```sh
./formal/replay_lean.sh /path/to/mathlib /path/to/lean/bin
```

The Mathlib checkout needs its compiled dependency cache. [Scope admission](formal/SCOPE.md) · [Independent semantic review](formal/POST-BUILD-REVIEW.md) · [Clean replay](formal/FULL-REPLAY.log)
