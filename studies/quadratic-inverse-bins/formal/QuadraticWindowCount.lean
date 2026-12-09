import ArbitraryAffineWindowCount

open ArbitraryAffine
open scoped BigOperators

namespace QuadraticInverse.Bias

variable {p q : ℕ} [NeZero p]

theorem productStarts_card {J : Type*} [Fintype J] [DecidableEq J] (hq : q ≤ p)
    (b : J → ZMod p) :
    (Finset.univ.filter (fun s : J → ZMod p => ∀ j, InWindow q (s j) (b j))).card =
      q ^ Fintype.card J := by
  classical
  let A := Finset.univ.filter (fun s : J → ZMod p => ∀ j, InWindow q (s j) (b j))
  let B (j : J) := Finset.univ.filter (fun s : ZMod p => InWindow q s (b j))
  let e : A ≃ ((j : J) → B j) :=
    { toFun := fun s j => ⟨s.val j, show s.val j ∈ B j from Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp s.property).2 j⟩⟩
      invFun := fun s => ⟨fun j => (s j).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp (s j).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_pi] at he
  have he' : A.card = ∏ j, (B j).card := by simpa only [Fintype.card_coe] using he
  change A.card = _
  rw [he']
  have hc (j : J) : (B j).card = q := windowStarts_card hq (b j)
  simp [hc]


end QuadraticInverse.Bias
