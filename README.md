# Emergent Discoveries

A public record of AI-assisted mathematical research, with proofs and computations readers can check. Emergent's research system is private. This repository provides the statements, worked examples, proof sources, and replay instructions.

## Featured results

| Result | Contribution | Evidence |
| --- | --- | --- |
| [Berner–Juhász dense-set game](conjectures/topology-grand-challenge/BERNER-JUHASZ.md) | A ZFC construction for a problem posed in *Open Problems in Topology II*. The proof connects Dow's tree construction to sequence amalgamation and checks counterplays against both players. | [Complete Lean proof and kernel replay](conjectures/topology-grand-challenge/VERIFICATION.md). Expert review and priority are pending. |
| [Five-symbol shared relay](conjectures/shared-function-term-coding/EXACT-D5.md) | A table produces 401 distinct outputs on Riis's ordered-image objective. Two exhaustive searches certify the upper bound. | [Executable witness and search](conjectures/shared-function-term-coding/reproduction/exact-five/). The upper certificate is computational. Outside replay and priority are pending. |
| [Exact memory for chronological replay](studies/chronological-replay-memory/README.md) | Two schedules with the same terminal law need three and four hidden states to reproduce the full chronological law. The classification covers every finite schedule in the model. | [Reviewed Lean claim](studies/chronological-replay-memory/README.md#lean-checked-claim) and an [executable decision rule](formal/Publication/ChronologicalReplay/DepthDecision.lean). |

## What the research workflow shows

The cases above illustrate three ways the project develops a result: connect existing mathematics to an external question, search for a witness and certify optimality, or find a structural rule and prove it over a family. Start with each worked example, then follow the proof or replay to see which claims it supports.

Comparative performance has separate evidence. In the Latin-square comparison, all five arms solved all 16 masked cases in each of three blocks. The experiment found no advantage from theorem reuse on that workload. The archive also retains failed approaches and corrections, including the four-cycle that refuted the original universal claim about binary transport. [Matched comparison](studies/latin-witness-capacity/data/five-arm-summary.json) · [Binary transport correction](studies/binary-periodic-transport/ERRATUM.md)

## Browse, reproduce, or cite

- [Lean catalog](formal/README.md) lists the exact claims admitted through the repository's review and publication checks.
- [Studies](studies/README.md) links to reviewed studies and historical reports by topic.
- [Research under review](conjectures/README.md) identifies the checked results and open questions in each dossier.
- [Research archive](archive/README.md) preserves earlier results, comparisons, corrections, and release history.

Use the reproduction instructions in each study. Cite the study and the commit or release used. Counterexamples, reproduction reports, and pointers to prior work are welcome. [Publication rules](formal/CONTRIBUTING.md) · [Citation metadata](CITATION.cff) · [Issue tracker](https://github.com/skishore23/emergent-discoveries/issues)
