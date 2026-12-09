import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic

namespace OneCoordinate

abbrev Word (n : ℕ) := Fin n → Fin 5

/-- At some original coordinate the two labels differ by 2 or −2 modulo 5. -/
def Distinguishable {n : ℕ} (x y : Word n) : Prop :=
  ∃ i : Fin n, x i - y i = 2 ∨ x i - y i = 3

/-- The map is defined on the induced domain. For representatives in [0, 1),
the circular distance is min (|x − y|) (1 − |x − y|). -/
def StrictChart {n : ℕ} (D : Finset (Word n)) (f : ↥D → ℝ) : Prop :=
  (∀ x, 0 ≤ f x ∧ f x < 1) ∧
    ∀ x y, Distinguishable x.val y.val →
      (2 : ℝ) / 5 < |f x - f y| ∧ |f x - f y| < (3 : ℝ) / 5

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ (D : Finset (Word n)) (f : ↥D → ℝ), StrictChart D f → D.card ≤ 2 ^ (n + 1)) ∧
      ∃ (D : Finset (Word n)) (f : ↥D → ℝ), StrictChart D f ∧ D.card = 2 ^ (n + 1)

end OneCoordinate
