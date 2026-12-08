import Publication.NativeFiveHalves.Spec

open scoped BigOperators

namespace Emergent.BoundedFanIn

/-- The exact induced chart on the two-input native 5/2 alphabet. -/
noncomputable def sumDeletionTwo : FiniteGraph where
  Vertex := {u : Fin 2 → Fin 5 // (∑ i, (u i).val) % 5 ≠ 0}
  finite := by
    classical
    exact Fintype.ofFinite _
  conf u v := ∀ i, (fraction 5 2 (by decide)).conf (u.val i) (v.val i)
  refl u i := (fraction 5 2 (by decide)).refl (u.val i)
  symm u v h i := (fraction 5 2 (by decide)).symm (u.val i) (v.val i) (h i)

/-- No exact two-output map, even when each output has its own target. -/
def SumDeletionTwoNoTwoOutputs : Prop :=
  ∀ Y : Fin 2 → FiniteGraph, (∀ i, BelowFraction 5 2 (Y i)) →
    ¬ ∃ f : sumDeletionTwo.Vertex → (strong Y).Vertex, Cohom sumDeletionTwo (strong Y) f

/-- Three outputs suffice for every admissible triple of smaller native targets. -/
def SumDeletionTwoThreeOutputs : Prop :=
  ∀ Y : Fin 3 → FiniteGraph, (∀ i, BelowFraction 5 2 (Y i)) →
    ∃ f : sumDeletionTwo.Vertex → (strong Y).Vertex, Cohom sumDeletionTwo (strong Y) f

def SumDeletionTwoOutputMinimum : Prop :=
  SumDeletionTwoNoTwoOutputs ∧ SumDeletionTwoThreeOutputs

end Emergent.BoundedFanIn
