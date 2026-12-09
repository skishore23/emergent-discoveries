# Conjecture: Near-perfect recovery and optimal Rényi entropy in shared-function term coding

Four encoders receive the pairs $(x_1,y_1)$, $(x_1,y_2)$, $(x_2,y_1)$ and
$(x_2,y_2)$. All use a single table. Given the four outputs, the receiver
must identify all four input values. An output has a singleton fiber when
exactly one input quadruple produces it.

The manuscript proposes a family of tables whose singleton fraction tends
to one while simultaneously attaining the known optimal asymptotic Rényi
entropy rates. At 11 symbols, all 14,641 ordered inputs can be checked.

| Shared table | Inputs uniquely recoverable | Largest output fiber |
| --- | ---: | ---: |
| Published quadratic | 3,300 (22.5%) | 31 |
| Reciprocal | 8,800 (60.1%) | 161 |
| Reciprocal with the zero row replaced by the identity | 7,260 (49.6%) | 23 |

The manuscript also gives proposed proofs for the exact reciprocal image
formula on complete rectangular grids and the leading information-loss
coefficient when the two sides have different sizes over finite fields.
Two exhaustive implementations confirmed the exposed four-symbol value
$D_4=162$ and reproduced the published two- and three-symbol values.
[Manuscript](MANUSCRIPT.md) · [Reproduction](reproduction/README.md)

**Review status.** The pinned Lean check covers guarded unique recovery
for the original reciprocal table. The rectangular counts, modified table,
and asymptotic entropy arguments are manuscript claims with finite checks.
Publication priority and independent review of the complete argument are
pending. [Lean replay receipt](reproduction/evidence/lean-replay.txt) ·
[Fiber counts](reproduction/evidence/fiber-tails.json)
