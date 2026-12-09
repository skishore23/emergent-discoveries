# Independent original-semantics review

The checked theorem is `JointCycle.statement_proof`. The independently
reviewed statement was pinned before proof work at
`91628cb55c5d953ac1b189afa39b7263f316b05d2d5eca0c0b2454d6e57d1716`.
The clean replay rebuilt 21 proof modules with warnings treated as
errors and replayed each module separately in the kernel on Lean 4.36.0
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The checked
theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
The claim is the output of the rebuilt definitions and theorem check.

The alphabet is the nonzero subtype of a field of cardinality t³ and
characteristic t for a prime t. At the right vertex i the two ordered
cells use its right label and the left labels at i and its cyclic
successor. Both arrays range independently over the complete alphabet,
including repetitions. Goodness is full-field injectivity of
u ↦ u + a u^t. The trace and cardinal portions of the proof do not
change that test. A good row uses its unique nonzero inverse, and a
bad row uses a times the right label. The moments count original
ordered colliding assignments, with identical pairs included, and the
singleton deficit counts original inputs in full fibers of size above
one. Both natural moment deviations and singleton count are bounded
after multiplication by t by the same constant times the input mass.
The quantifier order allows that constant to depend on the fixed cycle
length and requires its uniformity over the field and prime.

The proof sets the native scale (t³−1)^(2ℓ). The upper and lower
identity-return counts and the prime-dependent good row count are
linked to the literal fibers by affine root reconstruction. The
cross term is bounded using the number of good identity outputs and
the per-output bad-root cap. This yields the exact finite theorem and
the native singleton/order-two asymptotics stated in the draft.
