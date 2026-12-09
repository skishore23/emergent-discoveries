# Conjecture: Pentagon charts with arbitrary unary-sum inverse decoders

> **Research manuscript for review.** The Lean modules, replay records,
> and scope reviews document the verification completed so far.
> Formal publication approval is pending.

A receiver sees two physical bin labels \(y_1,y_2\) in \(\mathbb F_5\) and reconstructs the native word \((y_1,y_2+h(y_1))\). Use \(y_1\in\{0,1,2,3\}\), \(y_2\in\{0,2\}\), and let \(h\) take values \(0,0,1,1\) on the first axis. Put the four first-axis positions at \(0.18,0.20,0.59,0.62\) and the two second-axis positions at \(0,1/2\). Each position lies in its original half-open bin. If \(y_2\) differs, the second axis witnesses strict separation. If \(y_2\) agrees, the first-label pairs \((0,1),(1,2),(2,3)\) give confusable native digits. Every nonconfusable first-label pair \((0,2),(0,3),(1,3)\) has physical separation strictly between \(2/5\) and \(3/5\). All eight words give a valid strict chart. On the line \(y_2=0\), the two successive second differences of \(h\) are \(1\) and \(-1\), so even on these occupied bins this exact inverse is outside the ambient quadratic class.

## Theorem

Let \(D\subseteq\mathbb F_5^n\) have arbitrary physical bin assignments \(b:D\to\mathbb F_5^m\) and whole-word offsets \(o_j(x)\in[0,1/5)\). The physical coordinate is \(\operatorname{val}(b_j(x))/5+o_j(x)\). Whenever two original source labels differ by cyclic distance at least two on some source axis, require actual circular distance strictly greater than \(2/5\) on some physical output axis.

Suppose one vector-valued unary function \(g_j:\mathbb F_5\to\mathbb F_5^n\) per physical bin and a constant \(a\in\mathbb F_5^n\) give the exact inverse \(x=a+\sum_j g_j(b_j(x))\) for every retained word. With \(L=384160000000\),
\[
 Lm\le(L+1)n \quad\Longrightarrow\quad |D|^L\,2^n\le5^{Ln}.
\]
There is no bound on how many bin functions can contribute to one native digit. The displayed \(L\) is a verified sufficient constant. [Exact Lean claim](formal/CLAIM.txt)

## Proof

In an original two-bin product window, every unary function is affine in its binary choice, with column equal to its successive physical chord. If a start admits two disjoint invertible chord minors on the same \(k\) source rows, the checked two-block energy bound limits its occupied fraction. Independent matching of fresh starts through the two column groups retains a binomial number of common pivot rows after adaptive repivoting. Averaging yields the exact finite occupancy factor \((199/200)^k\).

Choose a largest reference pair of common minors. On each other source row, clear each pivot block in turn. If the two residuals had nonzero chords on distinct nonpivot axes, one could independently set those starts and augment both minors. Hence one residual uses at most one nonpivot axis. Fix the original pivot source labels and the physical pivot bins. Their cardinality cost is \(5^{3k}\). Every remaining original source digit can now be recovered from at most one physical bin. The checked sparse inverse theorem bounds that slice using its original strict witnesses. The final natural-number inequalities account for the lost cardinality and width. [Sparse inverse proof and replay](https://github.com/skishore23/emergent-discoveries/pull/30)

Problem 7.1 of de Boer, Buys and Zuiddam asks for which rational boundaries fraction graphs converge in asymptotic spectrum distance from below. Their Theorem 4.12 supplies the equivalent circle-graph formulation. The unrestricted question remains open. The theorem above gives an obstruction for unary-sum inverse decoders at the pentagon boundary. [Original question](https://arxiv.org/html/2404.16763v2#S7)

## Replay

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this study directory run the following with the checked sparse study's `formal` directory at commit `e8a8fd5d6e060748a55aef2e37c5143fff6c813e`.

```sh
./formal/replay_lean.sh /path/to/mathlib /path/to/lean/bin \
    ../arbitrary-domain-affine-bins/formal ../quadratic-inverse-bins/formal \
    /path/to/pentagon-sparse-inverse/formal
```

The script performs a clean build, checks the allowed axioms, replays each module with `leanchecker` and regenerates the exact claim. [Scope admission](formal/SCOPE-REVIEW.md) · [Post-build review](formal/POST-BUILD-REVIEW.md) · [Independent kernel replay](formal/FULL-REPLAY.log)
