# A guarded family of coordinated exchanges in a seven-cycle code

Emergent research project · computational certificate

In a 45-coordinate side book, deleting one incumbent leaves a second word that blocks the desired insertion. Delete both and insert two mutually separated words. In the example below, the replacement at row 137 hits both incumbents, while the replacement at row 136 hits only the incumbent at row 136. The same exchange is valid in a whole product of stationary factors. On the 65,022,604,413,264 contexts selected by an odd-parity guard, it gains one unit of score per context. Substitution through a pinned 700-coordinate construction gives $\Theta(C_7)>3.258840745092116107389603946877$. [Certificate and replay](README.md)

## Native exchange

Write $x\sim y$ if $x_i-y_i\in\{0,1,-1\}\pmod 7$ for every coordinate $i$, including the case $x=y$. An independent code has no distinct $x\sim y$. A packed integer denotes five consecutive residues in little-endian base seven. Rows 136 and 137 of LaVerdi’s key-9 book share the seven stationary factors indexed $(0,0,0,0,1,6,2)$. The stationary columns are $(0,1,2,3,6,7,8)$, with zero-based row and column numbering. The two mutable columns are 4 and 5.

| Row | Deleted packed pair | Inserted packed pair |
| --- | --- | --- |
| 136 | $(14733,16046)$ | $(2385,16040)$ |
| 137 | $(10219,13358)$ | $(12277,13358)$ |

For a stationary context $s$, form the full word by putting $s$ and the mutable pair back into their original positions. The certificate checks each insertion against each of the 14,189 original product rows. A mutable coordinate must first have a confusable choice in the source row’s corresponding factor. For each row that passes those two tests, intersect each stationary factor with the set of context points confusable with some point of that row factor. Any empty intersection excludes that row for all contexts. The surviving rows give exactly the blockers shown above, with each stationary match equal to the proposed context and each surviving mutable match a singleton. Direct residue checks separate the two insertions at the same context. Distinct contexts differ in at least one independent stationary factor, which separates all new words belonging to them. These checks justify simultaneous exchange and preserve $J_9=121990576607648565809135$. [Exchange specification](work/family-candidate-06.json) · [Independent incidence audit](audit/check-family.py)

## The parity guard and the mass polynomial

The original parity port uses two neighborhood flags for each point after the pinned left phase map. Restrict to stationary context points with exactly one flag in each factor. Let $e_i$ and $o_i$ count the first-flag and second-flag points in stationary factor $i$. Direct flag evaluation of the four mutable pairs gives score change $+1$ at odd second-flag parity and $-1$ at even parity. There are

$$
\frac{\prod_i(e_i+o_i)-\prod_i(e_i-o_i)}{2}
=65022604413264
$$

odd contexts and $44472573352048$ even contexts. Exchange exactly the odd contexts. The score grows from $44484967336792958025237$ to $44484967401815562438501$. The audit also counts odd contexts by a two-state integer recurrence. [Phase and incidence data](data/independent-incidence.json)

For the native product construction, a node has neutral port $N$, two ports $A,D$ and fixed ports $B,O,H,V$. The latter use the pinned substitution rules. A modified binary node uses a compatible left source $S$ and the right child $R$. A side book $J$ for a branch is partitioned into its free part $F$ and its complement $E$, with masses $Q$ and $|J|-Q$. The three modified ports are disjoint unions of boxes

$$
\begin{aligned}
N'&=(S_N\times R_N)\;\dot\cup\;(F_H\times R_D)\;\dot\cup\;(F_V\times R_A),\\
A'&=(S_A\times R_N)\;\dot\cup\;(E_H\times R_D),\\
D'&=(S_D\times R_N)\;\dot\cup\;(E_V\times R_A).
\end{aligned}
$$

For the same right port, separation reduces to the corresponding left separation, including $F\perp E$ for the common independent book. For differing right ports or fixed-port branches, the verifier uses the checked base relation and substitution rules. Cross-node checks recurse only on compatible frames with the requisite common side book. All 44 affected branches across 30 raw nodes use the same repaired partition in the same prescribed phase frame. The verifier checks those consumers, the pinned rules, and an explicit native word with ten port paths. [Recursive verifier](work/native-05.py) · [Guarded-family verifier](work/native-07.py)

The terminal union has 22,001 Cartesian rectangles, each with ten consecutive port blocks of total width 700. The port checks establish independence within each rectangle. A separating prefix accounts for 241,631,680 rectangle pairs. The remaining 379,320 pairs separate in a checked tail. Each pair has a block where all corresponding words separate. Thus the construction is independent in the original strong product, the rectangles are disjoint, and their exact cardinalities add.

With $x=Q_9-Q_{9,\mathrm{LaV}}$ and $J_9$ fixed, disjoint unions add and products multiply. Unrolling the pinned layout yields an integer polynomial $M(x)$ of degree eight with positive coefficients. The independent integer recurrence checks it at $x=0,1,\ldots,15$ and at $x=65022604413264$. Each occurrence of $x$ consumes a 45-coordinate factor, so the recurrence polynomial has degree at most 15. The values at the first 16 points identify it exactly. [Polynomial and branch list](work/polynomial-06.json) · [Separate recurrence](audit/check-family.py)

## Exact comparison and scope

Let $M=M(65022604413264)$ and let $p=3258840745092116107389603946877$. The verifier checks

$$
M>M(1)>M(0),\qquad
p^{700}<M\cdot 10^{21000}<(p+1)^{700}.
$$

Here $M(0)$ is the pinned incumbent and $M(1)$ the earlier singleton repair. All three exact cardinalities and the positive differences are recorded as integers. The strict lower endpoint exceeds the catalogued LaVerdi endpoint by about $3.31\times 10^{-14}$. The result concerns one fixed outer layout and one side-book family. A general composition principle, a full Lean independence proof, and outside reproduction remain open. [Exact integers](work/family-certificate-07.json) · [Public comparison](https://teorth.github.io/optimizationproblems/constants/9a.html) · [Lean statement](../Spec.lean)

## Attribution

Alexander LaVerdi supplied the comparison certificate, side books and outer rectangle layout. The underlying products build on work by Yu Gao, Pjotr Buys, Sven Polak, Jeroen Zuiddam and Ravi Tandon. Zach Sparks implemented the mixed-port separation framework. Emergent contributed the paired exchange, the compatible parity-guarded family, and its executable native lift. [LaVerdi’s pinned certificate](https://github.com/alexanderlvdi/verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/19-shannon-capacity-c7) · [Gao](https://arxiv.org/abs/2607.27869) · [Buys–Polak–Zuiddam](https://arxiv.org/abs/2607.29681) · [Tandon](https://arxiv.org/abs/2608.30273) · [Sparks formalization](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/d14e29922f5be45fedf54bc7a8b03427dbcdaa0a)
