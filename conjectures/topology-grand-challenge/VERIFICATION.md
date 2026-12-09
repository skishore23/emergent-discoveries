# Verification scopes

## Berner–Juhász game statement and tree reconstruction

The Lean specification elaborates under the same pinned toolchain. Legal rounds use a dependent pair of a dense set and a point belonging to it. Strategies know all previous legal rounds. The payoff tests density of the range of the selected points, and the existential statement asks for a nonempty regular $T_1$ space with a counterplay for each strategy of each player. The current source hash identifies a draft pending independent scope approval. There is no formal proof of its `statement` yet. The paper check verifies the sequence amalgamation on Dow's actual generators and independently derives the space properties for the simpler single-deletion generators, including the exact role of the bounding number. [Statement receipt](BERNER-JUHASZ-SPEC.log) · [Direct tree reconstruction](DOW-TREE-RECONSTRUCTION.md) · [Game proof](BERNER-JUHASZ.md)

## Exact interval certificate

The strict build and the separate Lean kernel replay certify that the stated two families of closed intervals do not admit escaping matches after any two real phase shifts. The spectral example and the homeomorphism from the local-matching hull to the suspension are paper arguments. The Lean theorem supplies the separation obstruction inside the first answer. [Statement scope](PROXIMAL-SCOPE.md) · [Replay](replay-lean.sh) · [Generated claims and receipt](LEAN-REPLAY.log)

## Winding certificate

The combined replay also checks the statement that no real rate gives bounded winding deviation on all prefixes of an integer word satisfying the period-doubling recurrence. It uses the fixed statement hash, a strict source build, a separate kernel check, and the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The Python check counts the 1s by both the substitution and the valuations of the prefix indices. The pure point input and the homotopy argument remain paper obligations. [Statement scope](BUNDLE-SCOPE.md) · [Paper argument](TORUS-BUNDLES.md)

## Arithmetic and permutation checks

The independent check of the group argument enumerates every subgroup of each product $S_2\times S_3$, $S_2\times S_4$, $S_3\times S_3$, and $S_2^3$, by adjoining each possible generator and closing under multiplication. It checks transitivity on every declared part, then directly checks the fixed-point condition and parity of each element. The all-degree local tests come from paper proofs. The exact finite checks are diagnostic verification on the complete specified small groups and explicit examples, with no generated evaluation population or claim of computational performance.

The arithmetic verification separately recomputes the worked discriminant from the input polynomial, tests separability by its gcd with its derivative and checks congruence witnesses directly by integer arithmetic. The finite congruence sweep tests moduli 1 through 512 for four recorded fibers. Symbolic coefficient expansion checks the auxiliary quintic resolvent, including its doubly degenerate example. Enumerating the 20 affine permutations gives two orbits of size 10 on signed pairs, an independent check of the quintic calculation. The all-prime result rests on the CRT and local root arguments in the dossier. [Arithmetic proof](BOHR-POLYNOMIALS.md) · [Monodromy proof](BOHR-MONODROMY.md) · [Verifier](verify_examples.py) · [Replay receipt](EXAMPLE-REPLAY.log)

For the odd-power family the replay derives the centered cubic discriminant by symbolic computation and enumerates every triple of nonzero linear forms in dimensions one through three over $\mathbb F_3$. It checks that the kernels never cover the entire vector space. Whenever they cover the chosen affine slice, it verifies that they partition the slice and their restrictions are proportional. This checks the finite group argument in the cubic case independently of the number-field proof. [Proof](BOHR-ODD-POWER-CUBICS.md) · [Replay receipt](EXAMPLE-REPLAY.log)

From this directory, replay the finite checks with `python -B verify_examples.py` using SymPy 1.14.0. Run `bash replay-lean.sh <mathlib-checkout> <lean-bin-directory>` with a built Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Lean 4.36.0. The script verifies the two specification hashes and their exact axiom lists before replay.
