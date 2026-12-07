# Pending Lean specifications

These are statements under formalization. Lean checks that their definitions and propositions are well formed. The repository has yet to certify proofs of either complete claim.

- Latin capacity uses actual square entries and the first accepting query for each private record. It asks for the exact maximum for every order from three onward, according to abelian isotopy. [Specification](Publication/LatinSpec.lean)
- Two-ring repair uses sequential swaps of editable successors and requires each prescribed ring to form exactly one cycle. It asks for the feasibility conditions, simultaneous minimum swaps and changes, and a schedule that touches only slots it changes. [Specification](Publication/RingSpec.lean)

The Latin solver's quadratic running time and the ring solver's linear running time are outside these statements. Review those as separate claims before citing them as Lean-checked.
