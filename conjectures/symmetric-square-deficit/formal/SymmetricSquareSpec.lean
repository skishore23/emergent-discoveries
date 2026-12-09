import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace SymmetricSquare

/-- The input lists row labels first and column labels second.
The output lists the four observed symbols in row-major order. -/
def orderedOutput {n : ℕ} (f : Fin n → Fin n → Fin n)
    (input : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  let (x, z, y, w) := input
  (f x y, f x w, f z y, f z w)

/-- The finite image of the original ordered map on all input tuples. -/
def imageDeficit {n : ℕ} (f : Fin n → Fin n → Fin n) : ℕ :=
  n ^ 4 - (Finset.univ.image (orderedOutput f)).card

/-- The finite symmetric-square deficit bound. -/
def DeficitBound : Prop :=
  ∀ (n : ℕ) (f : Fin n → Fin n → Fin n), (∀ x y, f x y = f y x) →
    3 * n ^ 4 + 2 * n ^ 2 ≤ (n + 1) * imageDeficit f + 7 * n ^ 3

end SymmetricSquare
