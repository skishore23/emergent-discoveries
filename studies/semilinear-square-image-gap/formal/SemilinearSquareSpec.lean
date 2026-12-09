import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace SemilinearSquare

universe u

abbrev Square (K : Type u) := (K × K) × (K × K)

/-- The shared table, with an independently chosen Frobenius exponent at each row label. -/
def localTable {K : Type u} [Field K] {m : ℕ}
    (a b : K → K) (e : K → Fin m) (x y : K) : K :=
  a x * y ^ (2 ^ (e x).val) + b x

/-- Input is the ordered row-label pair and ordered column-label pair.
Output is the two ordered rows of relay symbols. -/
def output {K : Type u} (f : K → K → K) (input : Square K) : Square K :=
  let ((x₁, x₂), (y₁, y₂)) := input
  ((f x₁ y₁, f x₁ y₂), (f x₂ y₁, f x₂ y₂))

/-- All ordered inputs are included, with repeated row and column labels allowed. -/
def image {K : Type u} [Fintype K] [DecidableEq K] (f : K → K → K) :
    Finset (Square K) :=
  Finset.univ.image (output f)

/-- The difference between the number of original input tuples and the image cardinality. -/
def deficit {K : Type u} [Fintype K] [DecidableEq K] (f : K → K → K) : ℕ :=
  Fintype.card K ^ 4 - (image f).card

def statement : Prop :=
  ∃ C : ℕ, ∀ (m q : ℕ) (K : Type u) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (a b : K → K) (e : K → Fin m) (s : ℕ),
    Fintype.card K = q → q = 2 ^ m → (∀ x, a x ≠ 0) → q ≤ s ^ 4 →
      5 * q ^ 3 ≤ 2 * deficit (localTable a b e) + C * (m + 1) ^ 2 * s ^ 11

end SemilinearSquare
