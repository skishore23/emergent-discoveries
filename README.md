# Emergent Discoveries

Research notes with proofs, executable witnesses, and independent checks. An internal research agent generates candidate results. Each entry states the precise result, credits the closest prior work, and includes a reproduction command.

Emergent is a private research system. The MIT license applies to the research notes, witness data, and standalone verification code published in this repository.

| Result | Evidence |
| --- | --- |
| [Fibonacci bounds for binary-tree cuts](studies/binary-tree-cuts/README.md) | A proof for all tree sizes, an equality characterization, and an exact cut witness verified by max flow |
| [Exact binary-tree forcing by pairing leaves](studies/forcing-cherries/README.md) | A shape reduction, exact worst-case solver, and 100 independently checked original-tree witnesses |
| [Geometry of Observability](studies/geometry-of-observability/README.md) | A fixed-width tree family separating pointwise continuation equivalence from cheapest distinguishing-query search |
| [Exact static and dynamic capacity for ranked reserve plans](studies/pair-outage-capacity/README.md) | Deterministic linear-time solving and worst-case squared-logarithmic updates, each with original outage witnesses |

For future entries, use a separate directory under `studies/` with a worked example, claim and assumptions, proof or validation evidence, closest prior results, limitations, and a fresh-checkout reproduction command. Link each entry here and tag releases so findings can be cited by version. Evidence that invalidates or narrows an earlier result belongs alongside it.

We welcome exact prior-art references, counterexamples, and reproduction reports through GitHub Issues. The code and notes use the [MIT License](LICENSE). Citation metadata is in [CITATION.cff](CITATION.cff).
