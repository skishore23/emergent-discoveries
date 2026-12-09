import PrimeAffineSpec
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic

open scoped Pointwise BigOperators

namespace PrimeAffine

variable {p : ℕ} [Fact (Nat.Prime p)]

def signs (a : ZMod p) : Finset (ZMod p) := {0, a, -a}

private theorem signs_card {a : ZMod p} (ha : a ≠ 0) (hp : 2 < p) : (signs a).card = 3 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hh
    omega
  have hneg : a ≠ -a := by
    intro he
    have hz : (2 : ZMod p) * a = 0 := by
      calc
        (2 : ZMod p) * a = a + a := two_mul a
        _ = (-a) + a := congrArg (fun x => x + a) he
        _ = 0 := neg_add_cancel a
    exact (mul_ne_zero htwo ha) hz
  unfold signs
  rw [Finset.card_insert_of_notMem (by simp [ha, Ne.symm ha]),
    Finset.card_insert_of_notMem (by simpa using hneg), Finset.card_singleton]

theorem signedSum_card {ι : Type*} (S : Finset ι) (a : ι → ZMod p)
    (ha : ∀ i ∈ S, a i ≠ 0) (hp : 2 < p) :
    min p (2 * S.card + 1) ≤ (∑ i ∈ S, signs (a i)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hb := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hn : (∑ j ∈ S, signs (a j)).Nonempty := Finset.card_pos.mp (by omega)
    have hc := ZMod.cauchy_davenport (Fact.out : Nat.Prime p)
      (show (signs (a i)).Nonempty from ⟨0, by simp [signs]⟩) hn
    rw [signs_card (ha i (Finset.mem_insert_self _ _)) hp] at hc
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (show min p (2 * (S.card + 1) + 1) ≤
      min p (3 + (∑ j ∈ S, signs (a j)).card - 1) by omega).trans hc

theorem mem_signedSum {ι : Type*} (S : Finset ι) (a : ι → ZMod p) {x : ZMod p}
    (hx : x ∈ ∑ i ∈ S, signs (a i)) :
    ∃ c : ι → ZMod p, (∀ i, c i ∈ signs 1) ∧ x = ∑ i ∈ S, c i * a i := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨0, by simp [signs], ?_⟩
    simpa using hx
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨c, hc, rfl⟩ := ih hz
    have hy' : ∃ d ∈ signs (1 : ZMod p), d * a i = y := by
      simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, by simp [signs], by simp⟩
      · exact ⟨1, by simp [signs], by simp⟩
      · exact ⟨-1, by simp [signs], by simp⟩
    obtain ⟨d, hd, hd'⟩ := hy'
    refine ⟨Function.update c i d, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · simpa [hj] using hd
      · simpa [Function.update_of_ne hj] using hc j
    · rw [Finset.sum_insert hi, Function.update_self, hd']
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]

theorem card_ltThreshold {q : ℕ} (F : Finset (ZMod p))
    (h : ∀ x ∈ F, cyclicDistance x < q) : F.card ≤ 2 * q := by
  classical
  let P := (Finset.range q).image (fun i : ℕ => (i : ZMod p))
  have hsub : F ⊆ P ∪ -P := by
    intro x hx
    have hh := h x hx
    unfold cyclicDistance at hh
    rw [min_lt_iff] at hh
    rcases hh with hh | hh
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x.val, Finset.mem_range.mpr hh, ZMod.natCast_zmod_val x⟩)
    · by_cases hxz : x = 0
      · subst x
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (by simp at hh; omega), by simp⟩)
      · let _ : NeZero x := ⟨hxz⟩
        exact Finset.mem_union_right _ (Finset.mem_neg.mpr ⟨-x, Finset.mem_image.mpr
          ⟨(-x).val, Finset.mem_range.mpr (by rwa [ZMod.val_neg_of_ne_zero]),
            ZMod.natCast_zmod_val (-x)⟩, neg_neg x⟩)
  have hp : P.card ≤ q := Finset.card_image_le.trans_eq (Finset.card_range q)
  have hu := Finset.card_union_le P (-P)
  rw [Finset.card_neg] at hu
  have := Finset.card_le_card hsub
  omega

end PrimeAffine
