# Pending Lean specifications

These are statements under formalization. Lean checks that their definitions and propositions are well formed. See the [generated catalog](README.md) for approved proofs.

- Two-ring repair uses sequential swaps of editable successors and requires each prescribed ring to form exactly one cycle. It asks for the feasibility conditions, simultaneous minimum swaps and changes, and a schedule that touches only slots it changes. [Specification](Publication/RingSpec.lean)

The ring solver's linear running time is a separate claim outside this statement.
