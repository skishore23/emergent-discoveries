import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic

namespace FoldedCubeStorage

abbrev Vertex := Fin 16
abbrev Subset := Finset Vertex

/-- The five generators of the folded 5-cube in four-bit coordinates. -/
def adjacent (v w : Vertex) : Prop :=
  v.val ^^^ w.val ∈ ([1, 2, 4, 8, 15] : List Nat)

instance (v w : Vertex) : Decidable (adjacent v w) :=
  inferInstanceAs (Decidable (v.val ^^^ w.val ∈ ([1, 2, 4, 8, 15] : List Nat)))

def neighbors (v : Vertex) : Subset :=
  Finset.univ.filter (adjacent v)

def ShannonValid (h : Subset → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ v, h {v} ≤ 1) ∧
  (∀ S T : Subset, S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Subset, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ v, h (insert v (neighbors v)) = h (neighbors v))

/-- Each vertex stores one normalized unit at most and is recovered from its
actual five neighbors. The total entropy of the sixteen vertices is at most ten. -/
def statement : Prop :=
  ∀ h : Subset → ℝ, ShannonValid h → h Finset.univ ≤ 10

end FoldedCubeStorage
