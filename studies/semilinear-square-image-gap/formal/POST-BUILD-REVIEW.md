# Independent semantic review of the semilinear square theorem

The statement hash fixed before proof development is
`d711ebc761de17aacb649cd70ae480c2627728e97e12e0aaf99027c341b2b40e`.
The coordinator rebuilt all twelve modules from an empty directory
with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Each passed separately
through `leanchecker`. The theorem's axiom dependencies are exactly
`propext`, `Classical.choice`, and `Quot.sound`.

`SemilinearSquare.statement_proof` inhabits the original pinned
proposition. Both pairs of input labels range over the same full
field. The first pair gives the row labels, the second the column
labels. Every output keeps its literal position, and the image
includes every repetition and every possible row exponent. The
Frobenius exponent is chosen per row in `Fin m`, the field size is
exactly \(2^m\), and nonzero slopes make each row an invertible map.
The natural subtraction is the difference from the total number
of original assignments. The single existential constant precedes
all field and table choices. Choosing the least natural fourth-root
majorant turns the formal error term into
\(O((m+1)^2q^{11/4})=o(q^3)\), giving precisely the public leading
coefficient for the semilinear class. It does not quantify over
arbitrary shared functions.

The finite proof reaches the original statement by supplying the
translation-coverage bound to the previously checked conditional
proposition. The compiled norm-bucket comparison uses distinct
original row pairs, and the coverage proof retains the original
output shape and the row-order symmetry. Independently reviewed
paper evidence gives a sharper logarithmic factor. The public
formal claim is generated from the checked proposition, with the
weaker error expression used in Lean.

[Exact generated statement](CLAIM.txt) · [Clean replay](FULL-REPLAY.log) ·
[Statement-first review](SCOPE.md)
