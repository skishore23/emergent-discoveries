import JointCycleMultiplier
import JointCyclePolynomial

open Finset

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {t : ℕ} [Fact t.Prime]

/-- Both orientations of a good/bad factor have at most t right labels
at a fixed nonzero ratio. -/
theorem mixed_ratio_card {a b : Alphabet K} (ha : Good t a) (hb : ¬ Good t b)
    {j : ℕ} (hj : j = 1 ∨ j = t) {c : K} (hc : c ≠ 0) :
    ((univ.filter fun y : Alphabet K =>
      (localTable t a y).val ^ j / (localTable t b y).val = c).card ≤ t) ∧
    ((univ.filter fun y : Alphabet K =>
      (localTable t b y).val / (localTable t a y).val ^ j = c).card ≤ t) := by
  constructor
  · refine (card_le_card (t := univ.filter
      (fun y : Alphabet K => (localTable t a y).val ^ j = (c * b.val) * y.val)) ?_).trans ?_
    · intro y hy
      have he := (mem_filter.mp hy).2
      rw [localTable_bad_val hb, div_eq_iff (mul_ne_zero b.property y.property)] at he
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [mul_assoc] using he⟩
    · exact mixed_vertex_card_le ha (mul_ne_zero hc b.property) j hj
  · refine (card_le_card (t := univ.filter
      (fun y : Alphabet K => (localTable t a y).val ^ j = (b.val / c) * y.val)) ?_).trans ?_
    · intro y hy
      have he := (mem_filter.mp hy).2
      rw [localTable_bad_val hb, div_eq_iff (pow_ne_zero _ (localTable t a y).property)] at he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm ((localTable t a y).val ^ j)]
      exact he.symm
    · exact mixed_vertex_card_le ha (div_ne_zero b.property hc) j hj

omit [Fintype K] [DecidableEq K] in
/-- The product excluding the varied coordinate is independent of the new label. -/
theorem update_product {I : Type*} [Fintype I] [DecidableEq I]
    (g : I → Alphabet K → K) (y : I → Alphabet K) (i : I) (x : Alphabet K) :
    (∏ j, g j (Function.update y i x j)) = (∏ j ∈ univ.erase i, g j (y j)) * g i x := by
  rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Fixing all labels except the right label at a mixed vertex leaves at most t
choices for which the actual branch multiplier is one. -/
theorem mixed_return_slope_card {l : ℕ} (p : Assignment (Alphabet K) (l + 1))
    (G : Fin (l + 1) → Prop) [DecidablePred G]
    (hG : ∀ i, Good t (p.1 i) ↔ G i) (i : Fin (l + 1))
    (hm : (G i ∧ ¬ G (next i)) ∨ (¬ G i ∧ G (next i))) :
    (univ.filter fun x : Alphabet K =>
      let z := output (localTable t) (p.1, Function.update p.2 i x)
      (prefixCoeffs (periodic (rightSlope (t := t) G z))
        (periodic (rightShift (t := t) G z)) (l + 1)).1 = 1).card ≤ t := by
  let g (j : Fin (l + 1)) (x : Alphabet K) :=
    (localTable t (p.1 j) x).val ^ branchExponent (t := t) G j /
      (localTable t (p.1 (next j)) x).val ^ branchExponent (t := t) G (next j)
  let C := ∏ j ∈ univ.erase i, g j (p.2 j)
  have hC : C ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    div_ne_zero (pow_ne_zero _ (localTable t (p.1 j) (p.2 j)).property)
      (pow_ne_zero _ (localTable t (p.1 (next j)) (p.2 j)).property)
  have hf : (univ.filter (fun x : Alphabet K =>
      let z := output (localTable t) (p.1, Function.update p.2 i x)
      (prefixCoeffs (periodic (rightSlope (t := t) G z))
        (periodic (rightShift (t := t) G z)) (l + 1)).1 = 1)) =
      univ.filter fun x : Alphabet K => g i x = C⁻¹ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, branch_return_slope, output]
    change (∏ j, g j (Function.update p.2 i x j)) = 1 ↔ _
    rw [update_product]
    constructor
    · exact fun h => mul_left_cancel₀ hC (h.trans (mul_inv_cancel₀ hC).symm)
    · exact fun h => by rw [h, mul_inv_cancel₀ hC]
  rw [hf]
  rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simpa only [g, branchExponent, ite_eq_left ha, ite_eq_right hb, pow_one] using
      (mixed_ratio_card ((hG i).mpr ha) (fun h => hb ((hG _).mp h)) (Or.inr rfl)
        (inv_ne_zero hC)).1
  · simpa only [g, branchExponent, ite_eq_right ha, ite_eq_left hb, pow_one] using
      (mixed_ratio_card ((hG (next i)).mpr hb) (fun h => ha ((hG _).mp h)) (Or.inr rfl)
        (inv_ne_zero hC)).2

end JointCycle
