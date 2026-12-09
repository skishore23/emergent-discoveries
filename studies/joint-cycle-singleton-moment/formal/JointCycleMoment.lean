import JointCycleField

open Finset

namespace JointCycle

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem secondMoment_eq_sum_fiber_sq (f : A → A → A) (l : ℕ) :
    secondMoment f l = ∑ z : Fin l → A × A, (fiber f z).card ^ 2 := by
  unfold secondMoment
  rw [card_eq_sum_card_fiberwise
    (f := fun xy : Assignment A l × Assignment A l => output f xy.1)
    (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  have he : ((univ : Finset (Assignment A l × Assignment A l)).filter
        (fun xy => output f xy.1 = output f xy.2)).filter
        (fun xy => output f xy.1 = z) = fiber f z ×ˢ fiber f z := by
    ext xy
    simp only [mem_filter, mem_univ, true_and, mem_product, fiber]
    constructor
    · rintro ⟨he, h₁⟩
      exact ⟨h₁, he.symm.trans h₁⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.trans h₂.symm, h₁⟩
  rw [he, card_product, pow_two]

theorem assignment_card {K : Type*} [Field K] [Fintype K] (l : ℕ) :
    Nat.card (Assignment (Alphabet K) l) = (Fintype.card K - 1) ^ (2 * l) := by
  rw [Nat.card_prod, Nat.card_pi]
  simp [card_alphabet, pow_mul, pow_two, mul_pow]

end JointCycle
