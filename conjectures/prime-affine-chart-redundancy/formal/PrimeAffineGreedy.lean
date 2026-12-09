import PrimeAffineSpec
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power

open scoped BigOperators

namespace PrimeAffine

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G] [AddCommGroup G]

def subsetSums (a : ι → G) (T : Finset ι) : Finset G :=
  T.powerset.image (fun S => ∑ i ∈ S, a i)

def translate (F : Finset G) (g : G) : Finset G :=
  F.image (fun x => x + g)

theorem card_translate (F : Finset G) (g : G) : (translate F g).card = F.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

omit [DecidableEq ι] in
theorem subsetSums_nonempty (a : ι → G) (T : Finset ι) : (subsetSums a T).Nonempty := by
  refine ⟨0, Finset.mem_image.mpr ⟨∅, by simp, by simp⟩⟩

private theorem subsetSums_insert (a : ι → G) {i : ι} {T : Finset ι} (hi : i ∉ T) :
    subsetSums a (insert i T) = subsetSums a T ∪ translate (subsetSums a T) (a i) := by
  unfold subsetSums translate
  rw [Finset.powerset_insert, Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro S hS
  have hiS : i ∉ S := fun hh => hi (Finset.mem_powerset.mp hS hh)
  rw [Function.comp_apply, Function.comp_apply, Finset.sum_insert hiS, add_comm]

theorem greedySubsetSums (a : ι → G) (U : Finset ι) :
    ∃ T ⊆ U, (3 / 2 : ℝ) ^ T.card ≤ (subsetSums a T).card ∧
      ∀ i ∈ U \ T, (subsetSums a T).card ≤
        2 * (subsetSums a T ∩ translate (subsetSums a T) (a i)).card := by
  classical
  let candidates := U.powerset.filter
    (fun T => (3 / 2 : ℝ) ^ T.card ≤ (subsetSums a T).card)
  have hn : candidates.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by
    simpa using Finset.card_pos.mpr (subsetSums_nonempty a ∅)⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card hn
  obtain ⟨hTU, hg⟩ := Finset.mem_filter.mp hT
  refine ⟨T, Finset.mem_powerset.mp hTU, hg, ?_⟩
  intro i hi
  obtain ⟨hiU, hiT⟩ := Finset.mem_sdiff.mp hi
  by_contra! ho
  have hcard := Finset.card_union_add_card_inter (subsetSums a T)
    (translate (subsetSums a T) (a i))
  rw [card_translate, ← subsetSums_insert a hiT] at hcard
  have hgrow : 3 * (subsetSums a T).card ≤ 2 * (subsetSums a (insert i T)).card := by omega
  have hgrowR : (3 : ℝ) * (subsetSums a T).card ≤ 2 * (subsetSums a (insert i T)).card := by
    exact_mod_cast hgrow
  have hnew : insert i T ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hiU, Finset.mem_powerset.mp hTU⟩), ?_⟩
    rw [Finset.card_insert_of_notMem hiT, pow_succ]
    linarith
  simpa [Finset.card_insert_of_notMem hiT] using hmax _ hnew

theorem greedyCardBound {p r k : ℕ} (h : (3 / 2 : ℝ) ^ k ≤ (p : ℝ) ^ r) :
    k ≤ 2 * p * r := by
  have hp : (p : ℝ) ≤ 2 ^ p := by
    exact_mod_cast p.lt_two_pow_self.le
  have hh : (p : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p) := by
    rw [pow_mul]
    exact hp.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hh' := h.trans (pow_le_pow_left₀ (Nat.cast_nonneg p) hh r)
  rw [← pow_mul] at hh'
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3 / 2)).mp hh'

end PrimeAffine
