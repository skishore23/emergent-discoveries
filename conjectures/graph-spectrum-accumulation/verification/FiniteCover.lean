import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

namespace SpectralAccumulation

/-- Counting the lists that miss some point establishes a finite cover.
The proof does not assume independence between missed points. -/
theorem cover_of_counts {U C : Type} [Fintype U] [Fintype C]
    (keeps : U → C → Prop) [∀ u c, Decidable (keeps u c)]
    (trials misses : ℕ)
    (count : ∀ u, Fintype.card {c : C // ¬ keeps u c} = misses)
    (bound : Fintype.card U * misses ^ trials < (Fintype.card C) ^ trials) :
    ∃ f : Fin trials → C, ∀ u, ∃ i, keeps u (f i) := by
  classical
  by_contra noCover
  have missing (f : Fin trials → C) : ∃ u, ∀ i, ¬ keeps u (f i) := by
    by_contra noneMissing
    apply noCover
    refine ⟨f, fun u => ?_⟩
    by_contra uncovered
    exact noneMissing ⟨u, fun i h => uncovered ⟨i, h⟩⟩
  choose witness failure using missing
  let Bad (u : U) := Fin trials → {c : C // ¬ keeps u c}
  let assign (f : Fin trials → C) : Σ u : U, Bad u :=
    ⟨witness f, fun i => ⟨f i, failure f i⟩⟩
  have injective : Function.Injective assign := by
    intro f g same
    exact congrArg (fun p : Σ u : U, Bad u => fun i => (p.2 i).val) same
  have size : Fintype.card (Σ u : U, Bad u) = Fintype.card U * misses ^ trials := by
    rw [Fintype.card_sigma]
    have each (u : U) : Fintype.card (Bad u) = misses ^ trials := by
      unfold Bad
      rw [Fintype.card_pi_const, count]
    simp only [each, Finset.sum_const, Finset.card_univ]
    rfl
  have comparison := Fintype.card_le_of_injective assign injective
  rw [size, Fintype.card_pi_const] at comparison
  exact (not_lt_of_ge comparison) bound

end SpectralAccumulation

#print axioms SpectralAccumulation.cover_of_counts
