# Conjecture: An undetermined dense-set game in ZFC

The proposed answer to Berner and Juhász’s question is yes. There is a countable regular $T_1$ space on which neither player has a winning strategy. In each round, I names a dense set and II chooses a point from it. II wins when the chosen points are dense. The candidate proof also includes two ways to obtain the required tree topology. [Original problem, Chapter 8, Problem 1](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=74) · [Manuscript](BERNER-JUHASZ.md) · [Tree construction](DOW-TREE-RECONSTRUCTION.md)

Fix a proposed strategy for I. For a point $t$, reserve infinitely many rounds in which II will try to approach $t$. At every possible history in one of those rounds, the strategy offers a dense set containing a sequence converging to $t$. The proof constructs one sequence converging to $t$ that meets every offered sequence infinitely often. II can therefore select a legal unused point from it on each reserved round. Doing this for every $t$ gives a dense range and defeats I’s proposed strategy. In the opposite direction, the proof converts any winning strategy for II into a countable $\pi$-base. Dow’s space has uncountable $\pi$-weight. In a space with a countable $\pi$-base, II can instead win by visiting its members in order. [Dow’s 2014 construction](https://webpages.charlotte.edu/adow/piweight2.pdf)

The full Lean source is available for review. The final declaration has the unchanged pinned statement as its type. The 20-module build, separate kernel replay, and standard-axiom check pass locally. Independent publication review and priority review remain pending. [Final Lean proof](lean/DowTreeProof.lean) · [Pinned statement](BernerJuhaszSpec.lean) · [Replay instructions](VERIFICATION.md) · [Replay log](lean/DOW-TREE-REPLAY.log)

## Other conjecture-track manuscripts

| Problem | Proposed answer and evidence |
| --- | --- |
| [Proximality under tiling homeomorphisms](PROXIMALITY.md) | A homeomorphism can separate two proximal translation orbits, even in minimal one-dimensional hulls. The interval-separation component passed separate Lean kernel replay. |
| [Tiling bundles and Sturmian deformations](TORUS-BUNDLES.md) | The bundle examples have homotopy classes outside the Kronecker classes. Lean verifies the period-doubling winding obstruction. A [separate Sturmian argument](STURMIAN.md) treats positive finite-local roofs. |
| [Polynomial ranges in the Bohr integers](BOHR-POLYNOMIALS.md) | The proposed decision procedure covers all polynomials through degree seven, all [compositionally indecomposable polynomials](BOHR-MONODROMY.md), and [specified odd-power compositions](BOHR-ODD-POWER-CUBICS.md). The finite replay checks the permutation arguments and explicit local-root examples. General decomposable inputs remain open in this work. |
| [Efimov’s problem and weakly infinite-dimensional products](SET-THEORETIC-FRONTIERS.md) | Partial reductions and explicit failures. The general questions remain unresolved. |

The [source audit](SOURCES.md) tracks the original statements, hypotheses, and status of the five selected problems in Elliott Pearl’s 2007 collection. The [verification notes](VERIFICATION.md) give the code, commands, and scope of the checks. These manuscripts are on the conjecture track pending independent review of their full statements.
