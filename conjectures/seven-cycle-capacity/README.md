# Conjecture: A larger independent code in the 700th strong power of the seven-cycle

The pending claim is that the seven-cycle has a 700-coordinate independent code of the exact cardinality in the [Lean specification](Spec.lean). The proposed strict lower bound is $\Theta(C_7)>3.258840745092116107389603946877$. The executable certificate has passed internal replay in the original graph-product semantics. The full Lean independence proof and outside reproduction are pending. [Public frontier and LaV comparator](https://teorth.github.io/optimizationproblems/constants/9a.html)

## Worked exchange

Two words in a strong power of the seven-cycle are confusable when each coordinate difference modulo seven lies in $\{0,1,-1\}$. Pack five consecutive coordinates as one little-endian base-seven integer. The four words below share blocks 0–3 and 6–8, with values (45,45,45,45,37,6110,24). The middle two blocks change as follows.

| Source row | Old pair | Inserted pair |
| --- | --- | --- |
| 136 | (14733,16046) | (2385,16040) |
| 137 | (10219,13358) | (12277,13358) |

The row-137 insertion conflicts with both old words. The row-136 insertion conflicts only with the old row-136 word. The two insertions separate. The guarded construction repeats the exchange in 65,022,604,413,264 odd-parity contexts and keeps the side-book size fixed. In the internal certificate, exact projected incidence over all 14,189 source rows verifies the blockers for both insertion signatures. Distinct contexts separate in their shared stationary product of independent factors. The 700-coordinate replay checks all 44 affected routes and all 242,011,000 terminal rectangle pairs.

The public example checker verifies the conflicts among the four displayed words. It also checks both exact cardinality comparisons and both sides of the candidate's root enclosure.

    python3 conjectures/seven-cycle-capacity/check_example.py

The full replay rejected five mutations covering the blocker, the parity guard, the shared side book, and terminal separation. The complete certificate has a standalone replay using pinned upstream data. [Reproduction package](reproduction/README.md) · [Manuscript](reproduction/MANUSCRIPT.md)

## Fifth-power search checkpoint

A separate search for 368 words in five coordinates reached 367.
Its worked 366-word example gives a starting code whose axial
counts rule out every coordinate image of the shared core.
[Search scope and standalone replay](fifth-power/README.md)

## Attribution

The comparison and outer layout come from Alexander LaVerdi's pinned certificate. The construction uses product methods of Yu Gao, Pjotr Buys, Sven Polak, Jeroen Zuiddam, and Ravi Tandon, and the mixed-port separation framework implemented by Zach Sparks. Emergent contributed the paired repair, its guarded family, and an executable native replay of the candidate. [LaVerdi certificate](https://github.com/alexanderlvdi/verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/19-shannon-capacity-c7) · [Gao](https://arxiv.org/abs/2607.27869) · [Buys–Polak–Zuiddam](https://arxiv.org/abs/2607.29681) · [Tandon](https://arxiv.org/abs/2608.30273) · [Sparks formalization](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/d14e29922f5be45fedf54bc7a8b03427dbcdaa0a)
