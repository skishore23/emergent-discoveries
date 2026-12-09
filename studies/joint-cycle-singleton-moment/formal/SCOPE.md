# Scope review for the native joint cycle theorem

Independently accepted before proof development. The pinned source is
`JointCycleSpec.lean`, SHA-256
`91628cb55c5d953ac1b189afa39b7263f316b05d2d5eca0c0b2454d6e57d1716`.
Its statement was elaborated on Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Each assignment holds two independent arrays indexed by the vertices
on the two sides of the cycle. At right vertex i the output contains
the two original applications of the same table in order, from left
indices i and i+1 modulo the length parameter. Repeated original labels
are permitted. The nonzero field alphabet is used both for input and
output. Goodness is injectivity of the full-field row map. Finiteness
supplies its inverse and the zero calculation checks that the result
stays in the nonzero alphabet. A bad row is nonzero multiplication.

The singleton deficit counts original inputs, and the moment counts
all ordered equal-output input pairs including the diagonal. The
native mass is (t³−1)^(2ℓ). The two natural subtractions express both
directions of the finite error. The constant is quantified before t
and K and after ℓ, exactly as required by the independently reviewed
paper estimates. The field-size and characteristic guards name the
native t³ field and include t=2. The all-alphabet transfer and
unicyclic extension retain paper-proof status. This file pins a
proposition. Closing that proposition requires a separate build, axiom
check and independent kernel replay.
