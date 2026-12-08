import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic

namespace SpectralAccumulation.PentagonAlignment

abbrev Letter := Fin 5
abbrev Word (n : ℕ) := Fin n → Letter

/-- The two half-open bins with labels `a` and `a+1` lie in one confusable arc. -/
def inEdge (x a : Letter) : Prop := x = a ∨ x = a + 1

instance (x a : Letter) : Decidable (inEdge x a) := by
  unfold inEdge
  infer_instance

/-- The exact distinguishing relation after retaining the coarse labels in the closed circle. -/
def orderedDistinction (a b : Letter) (u v : ℝ) : Prop :=
  (b = a + 2 ∧ u < v) ∨ (a = b + 2 ∧ v < u)

def preserves (D : Finset (Word n)) (score : Word n → Fin n → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (∃ i, y i = x i + 2 ∨ x i = y i + 2) →
    ∃ i, orderedDistinction (x i) (y i) (score x i) (score y i)

/-- Fixing a confusable edge in each other coordinate must exclude a letter. -/
def missingLetter (D : Finset (Word n)) : Prop :=
  ∀ i (a : Word n), ∃ b : Letter, ∀ x ∈ D,
    (∀ j, j ≠ i → inEdge (x j) (a j)) → x i ≠ b

/-- The independently attained product-cut cardinality is an upper bound on all aligned maps. -/
def exponentialBound : Prop :=
  ∀ (n : ℕ) (D : Finset (Word n)) (score : Word n → Fin n → ℝ),
    preserves D score → D.card ≤ 4 ^ n

/-- An aligned product of four-letter domains realizes the upper bound. -/
def attainedBound : Prop :=
  ∀ n : ℕ, ∃ (D : Finset (Word n)) (score : Word n → Fin n → ℝ),
    preserves D score ∧ D.card = 4 ^ n

end SpectralAccumulation.PentagonAlignment
