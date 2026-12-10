# Emergent Discoveries

Emergent is an AI-assisted scientific research system that uses frontier reasoning models, persistent mathematical knowledge, computational experimentation and formal verification to discover new mathematics and algorithms. It proposes conjectures, searches for proofs and counterexamples, and explores whether the same mathematical ideas can solve other problems.

The Emergent system is private. Emergent Discoveries is the public record of that research. It collects results checked by the Lean proof assistant, open conjectures, and research notes with code and data for reproducing computations. Each study identifies the scope of its evidence, from individual examples to general proofs.

## Current focus

| Question | Review status |
| --- | --- |
| [Topology Grand Challenge](conjectures/topology-grand-challenge/README.md) | Conjecture-track manuscripts on the Berner–Juhász game, tiling dynamics, and Bohr-closed polynomial ranges, with Lean statements and reproducible checks. |
| [Near-perfect recovery in shared-function term coding](conjectures/shared-function-term-coding/README.md) | Conjecture-track manuscript on simultaneous singleton recovery and optimal Rényi rates. Exhaustive finite checks give the four-symbol maximum of 162. The exact unrestricted five-symbol maximum is 401. |
| [Finite-graph accumulation in asymptotic spectrum distance](conjectures/graph-spectrum-accumulation/README.md) | Research checkpoint for Problem 7.4. The qualitative classification passes separate kernel replay. The stronger quantitative Lean comparison assumes Tardif’s formula. |
| [Finite-graph density in asymptotic spectrum distance](conjectures/graph-spectrum-accumulation/DENSITY.md) | Research checkpoint for Problem 7.3. A countable counterexample at distance at least one half from every finite graph passes kernel replay. Independent publication review is pending. |
| [Bin-preserving maps at the pentagon boundary](conjectures/graph-spectrum-accumulation/LEFT-CONTINUITY.md) | Lean replay verifies the exact $4^n$ domain bound and its attaining construction. Research checkpoint for the unrestricted Problem 7.1. |
| [Sharp 4/3 shared-role rounding](studies/structural-rounding/README.md) | Lean-checked rational rounding, order-free product law and exact weighted repair reduction. Separate original-phase checks certify sharpness and the 15/11 gap. |
| [Exact phase-quotient obstructions](studies/phase-quotient-obstruction/README.md) | Lean-checked characterization of safe threshold identifications. The mark-count extension has a paper proof and finite replay with standalone formalization pending. |
| [Whole-word obstruction at the native five-halves boundary](studies/native-five-halves-obstruction/README.md) | Lean-checked obstruction with one strictly smaller target at equal input and output counts in every dimension from two onward. |
| [Exact diagonal-fiber rank for symmetric binary parity](studies/symmetric-parity-fiber/README.md) | Lean-checked rank equivalence for the literal binary parity matrix in every dimension. |
| [Shannon capacity of the seven-cycle](conjectures/seven-cycle-capacity/README.md) | Exact computational certificate for a 700-coordinate code. Full Lean proof and outside reproduction are pending. [Replay](conjectures/seven-cycle-capacity/reproduction/README.md) · [Manuscript](conjectures/seven-cycle-capacity/reproduction/MANUSCRIPT.md) · [Fifth-power search](conjectures/seven-cycle-capacity/fifth-power/README.md) |
| [Latin-square capacity](studies/latin-witness-capacity/README.md) | Lean-checked exact capacity from order three onward. |
| [Two-ring repair](studies/two-assigned-ring-repair/README.md) | Lean-checked feasibility and simultaneous exact minima for swaps and changed slots. |
| [Finite shared-state replay](studies/finite-shared-state-replay/README.md) | Lean-checked exact joint error with free or calibrated marginals. |
| [Exact memory for chronological replay](studies/chronological-replay-memory/README.md) | Lean-checked minimum for every finite schedule in the model. Three hidden states if no half-turn precedes another operation, four otherwise. |
| [Folded 5-cube storage](studies/folded-cube-storage/README.md) | Lean-checked Shannon-polymatroid upper bound of ten, matching the known binary storage code. |
| [Scalar recovery on folded odd cubes](conjectures/odd-folded-cube-storage/scalar/README.md) | Kernel-verified research checkpoint classifying the dimensions of translation-invariant scalar rules in characteristic two. |
| [Recovery entropy certificates](studies/recovery-entropy-certificates/README.md) | Lean-checked general recovery inequality and four native graph upper bounds. |
| [Spanning-tree failure capacity](studies/spanning-tree-failure-capacity/README.md) | Focused review candidate. The lower construction uses standard matroid shelling. The proposed contribution is the sharp upper bound under arbitrary rankings and preservation of the first surviving tree. |

[Lean-checked claims](formal/README.md) · [Pending specifications](formal/PENDING.md) · [Publication rules](formal/CONTRIBUTING.md) · [Research archive](archive/README.md)

## Research manuscripts for review

- Shared tables and even cycles. [Universal collision bound](conjectures/shared-table-cycle-collisions/README.md) · [Joint recovery and collision moments](conjectures/joint-cycle-singleton-moment/README.md) · [Semilinear square image bound](conjectures/semilinear-square-image-gap/README.md) · [Symmetric square image bound](conjectures/symmetric-square-deficit/README.md)
- Circle charts and inverse bins. [One-coordinate pentagon chart](conjectures/one-coordinate-pentagon-chart/README.md) · [Prime affine chart redundancy](conjectures/prime-affine-chart-redundancy/README.md) · [Affine bins on arbitrary domains](conjectures/arbitrary-domain-affine-bins/README.md) · [Sparse inverse bins](conjectures/pentagon-sparse-inverse/README.md) · [Quadratic inverse bins](conjectures/quadratic-inverse-bins/README.md) · [Unary-sum inverse decoders](conjectures/pentagon-unary-sums/README.md)

## Corrections and comparisons

The binary transport note originally claimed that every optimal wiring had short remaining return cycles. The same input permits a four-cycle. The corrected status distinguishes this retraction from checks of the optimum and constructed witnesses. [Correction and reproduction](studies/binary-periodic-transport/ERRATUM.md)

The Latin five-arm comparison gave 16 correct answers out of 16 to every arm in every block. It found no advantage from theorem reuse on that workload. The other exploratory studies do not establish an advantage over an equally informed ordinary researcher. [Five-arm results](studies/latin-witness-capacity/data/five-arm-summary.json)

## Cite or report an issue

Cite a study and its versioned artifact. Open a GitHub issue for a counterexample, a reproduction report, or relevant earlier work. [Citation metadata](CITATION.cff) · [Issue tracker](https://github.com/skishore23/emergent-discoveries/issues)
