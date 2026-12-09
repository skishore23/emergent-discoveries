import SemilinearSquareBuckets

open Finset

namespace SemilinearSquare

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

private noncomputable def constantRows (f : K → K → K) (idx : K ≃ Fin (Fintype.card K)) :
    Finset (K × K) := by
  classical
  exact univ.filter fun p => idx p.1 < idx p.2 ∧
    ∃ c : K, c ≠ 0 ∧ ∀ y, f p.2 y = f p.1 y + c

private def constantGrids (f : K → K → K) (B : Finset (K × K)) : Finset (Square K) :=
  (B ×ˢ (univ : Finset (Distinct K))).image fun (p, s) =>
    let c := f p.2 0 - f p.1 0
    (s.1, (s.1.1 + c, s.1.2 + c))

private def displacement (h : K ≃ K) (x : K) : K := h x - x

private def displacementGrids (h : K ≃ K) : Finset (Square K) :=
  (orderedCollisions (univ : Finset K) (displacement h)).image fun (x, y) =>
    ((x, y), (h x, h y))

private theorem const_grid_mem (f : K → K → K) (idx : K ≃ Fin (Fintype.card K))
    {x w c : K} {s : Distinct K} (hc : c ≠ 0) (hxw : x ≠ w)
    (he : ∀ y, f w y = f x y + c) :
    (s.1, (s.1.1 + c, s.1.2 + c)) ∈ constantGrids f (constantRows f idx) := by
  have h (p : K × K) (hp : p ∈ constantRows f idx)
      (hp' : ∀ y, f p.2 y = f p.1 y + c) :
      (s.1, (s.1.1 + c, s.1.2 + c)) ∈ constantGrids f (constantRows f idx) := by
    apply mem_image.mpr
    refine ⟨(p, s), mem_product.mpr ⟨hp, mem_univ _⟩, ?_⟩
    change (s.1, (s.1.1 + (f p.2 0 - f p.1 0), s.1.2 + (f p.2 0 - f p.1 0))) = _
    rw [hp', add_sub_cancel_left]
  by_cases hi : idx x < idx w
  · exact h (x, w) (mem_filter.mpr ⟨mem_univ _, hi, c, hc, he⟩) he
  · have hj : idx w < idx x :=
      lt_of_le_of_ne (le_of_not_gt hi) (fun hh => hxw (idx.injective hh.symm))
    have hcc : c + c = 0 := by
      rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]
    have hre (y : K) : f x y = f w y + c := by
      rw [he, add_assoc, hcc, add_zero]
    exact h (w, x) (mem_filter.mpr ⟨mem_univ _, hj, c, hc, hre⟩) hre

omit [DecidableEq K] [Field K] [CharP K 2] in
private theorem relative_on_input (f : K → K → K) (hf : ∀ x, Function.Injective (f x))
    (x w y : K) : rowRelative f hf (x, w) (f x y) = f w y :=
  congrArg (rowEquiv f hf w) ((rowEquiv f hf x).symm_apply_apply y)

private theorem bucket_grid_count {m : ℕ} (hK : Fintype.card K = 2 ^ m)
    (a b : K → K) (e : K → Fin m) (ha : ∀ x, a x ≠ 0)
    (r : Fin m) (p : K × K) (hp : p ∈ mixedRows a e r) :
    let f := localTable a b e
    let hf := row_injective a b e ha
    (displacementGrids (rowRelative f hf p)).card ≤ Fintype.card K * (2 ^ (m.gcd r.val) - 1) := by
  dsimp only
  let A := a p.2 / (a p.1) ^ (2 ^ r.val)
  let B := b p.2 - A * (b p.1) ^ (2 ^ r.val)
  obtain ⟨he, hn⟩ := (mem_filter.mp hp).2
  have hform (y : K) : rowRelative (localTable a b e) (row_injective a b e ha) p y =
      A * y ^ (2 ^ r.val) + B := by
    have h := relative_apply hK a b e ha p.1 p.2 y
    dsimp only at h
    rw [he] at h
    exact h
  have hd : displacement (rowRelative (localTable a b e) (row_injective a b e ha) p) =
      fun y => (A * y ^ (2 ^ r.val) + B) - y := by
    funext y
    exact congrArg (fun t => t - y) (hform y)
  unfold displacementGrids
  apply card_image_le.trans
  rw [hd]
  exact mixed_displacement_pairs_le hK (div_ne_zero (ha p.2) (pow_ne_zero _ (ha p.1)))
    ((relative_norm_one_iff (ha p.1) hK).mpr hn.symm)

private theorem translation_witness {m : ℕ} (hK : Fintype.card K = 2 ^ m)
    (a b : K → K) (e : K → Fin m) (ha : ∀ x, a x ≠ 0)
    (idx : K ≃ Fin (Fintype.card K)) {z : Square K}
    (hz : z ∈ translationPatterns ∩ image (localTable a b e)) :
    let f := localTable a b e
    let hf := row_injective a b e ha
    z ∈ constantGrids f (constantRows f idx) ∨
      ∃ r : Fin m, 0 < r.val ∧ ∃ p ∈ mixedRows a e r,
        z ∈ displacementGrids (rowRelative f hf p) := by
  let f := localTable a b e
  let hf := row_injective a b e ha
  obtain ⟨ht, hz⟩ := mem_inter.mp hz
  obtain ⟨⟨s, c⟩, _, hs⟩ := mem_image.mp ht
  obtain ⟨⟨⟨x, w⟩, y, v⟩, _, hi⟩ := mem_image.mp hz
  let h := rowRelative f hf (x, w)
  let r := exponentDifference (e x) (e w)
  let A := a w / (a x) ^ (2 ^ r.val)
  let B := b w - A * (b x) ^ (2 ^ r.val)
  have hform (t : K) : h t = A * t ^ (2 ^ r.val) + B :=
    relative_apply hK a b e ha x w t
  have hx : f x y = s.1.1 := congrArg (fun g => g.1.1) (hi.trans hs.symm)
  have hv : f x v = s.1.2 := congrArg (fun g => g.1.2) (hi.trans hs.symm)
  have hc1 : h s.1.1 = s.1.1 + c.1 := by
    rw [← hx, relative_on_input, hx]
    exact congrArg (fun g => g.2.1) (hi.trans hs.symm)
  have hc2 : h s.1.2 = s.1.2 + c.1 := by
    rw [← hv, relative_on_input, hv]
    exact congrArg (fun g => g.2.2) (hi.trans hs.symm)
  have hd1 : displacement h s.1.1 = c.1 := by unfold displacement; rw [hc1, add_sub_cancel_left]
  have hd2 : displacement h s.1.2 = c.1 := by unfold displacement; rw [hc2, add_sub_cancel_left]
  by_cases hr : r.val = 0
  · left
    have hA : A = 1 := by
      have h₁ := hform s.1.1
      have h₂ := hform s.1.2
      rw [hc1, hr, pow_zero, pow_one] at h₁
      rw [hc2, hr, pow_zero, pow_one] at h₂
      have hp : (A - 1) * (s.1.1 - s.1.2) = 0 := by
        linear_combination h₂ - h₁
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr s.2))
    have hB : B = c.1 := by
      have he := hform s.1.1
      rwa [hc1, hr, pow_zero, pow_one, hA, one_mul, add_right_inj, eq_comm] at he
    have hconst (t : K) : f w t = f x t + c.1 := by
      have he := hform (f x t)
      rwa [relative_on_input, hr, pow_zero, pow_one, hA, hB, one_mul] at he
    have hxw : x ≠ w := by
      intro he
      have hc := hconst 0
      rw [he] at hc
      exact c.2 (add_left_cancel (hc.symm.trans (add_zero _).symm))
    rw [← hs]
    exact const_grid_mem f idx c.2 hxw hconst
  · right
    have hA : A ≠ 0 := div_ne_zero (ha w) (pow_ne_zero _ (ha x))
    have hn : A ^ normPower m r.val = 1 := by
      by_contra hn
      have hinj := mixed_displacement_injective_of_norm_ne_one (b := B) hK hA hn
      apply s.2
      apply hinj
      change (A * s.1.1 ^ (2 ^ r.val) + B) - s.1.1 =
        (A * s.1.2 ^ (2 ^ r.val) + B) - s.1.2
      rw [← hform, ← hform]
      exact hd1.trans hd2.symm
    refine ⟨r, Nat.pos_of_ne_zero hr, (x, w), mem_filter.mpr
      ⟨mem_univ _, rfl, ((relative_norm_one_iff (ha x) hK).mp hn).symm⟩, ?_⟩
    change z ∈ displacementGrids h
    apply mem_image.mpr
    refine ⟨s.1, mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, s.2⟩, hd1.trans hd2.symm⟩, ?_⟩
    change (s.1, (h s.1.1, h s.1.2)) = z
    rw [hc1, hc2]
    exact hs


universe u

/-- Every realized translation comes from an oriented constant pair or from
a matching-norm pair in a nonzero exponent bucket. -/
theorem translation_coverage (K : Type u) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (m s : ℕ) (a b : K → K) (e : K → Fin m)
    (hK : Fintype.card K = 2 ^ m) (ha : ∀ x, a x ≠ 0) (hs : Fintype.card K ≤ s ^ 4)
    (hΔ : deficit (localTable a b e) ≤ 3 * Fintype.card K ^ 3) :
    ∃ B : Finset (K × K),
      (∀ p ∈ B, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ B ∧
        ∃ c : K, ∀ y, localTable a b e p.2 y = localTable a b e p.1 y + c) ∧
      (translationPatterns ∩ image (localTable a b e)).card ≤
        B.card * Fintype.card (Distinct K) + 14 * (m + 1) ^ 2 * s ^ 11 := by
  let f := localTable a b e
  let hf := row_injective a b e ha
  let idx := Fintype.equivFin K
  let B := constantRows f idx
  let R : Finset (Fin m) := univ.filter fun r => 0 < r.val
  let grids (r : Fin m) := (mixedRows a e r).biUnion fun p =>
    displacementGrids (rowRelative f hf p)
  refine ⟨B, ?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, c, _, hc⟩ := (mem_filter.mp hp).2
    refine ⟨fun hh => (ne_of_lt hlt) (congrArg idx hh), ?_, c, hc⟩
    intro hh
    exact (not_lt_of_gt hlt) (mem_filter.mp hh).2.1
  · have hsub : translationPatterns ∩ image f ⊆ constantGrids f B ∪ R.biUnion grids := by
      intro z hz
      rcases translation_witness hK a b e ha idx hz with hc | ⟨r, hr, p, hp, hg⟩
      · exact mem_union_left _ hc
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩,
          mem_biUnion.mpr ⟨p, hp, hg⟩⟩)
    have hB : (constantGrids f B).card ≤ B.card * Fintype.card (Distinct K) := by
      exact card_image_le.trans_eq (by rw [card_product, card_univ])
    have hg (r : Fin m) (hr : r ∈ R) : (grids r).card ≤ 14 * (m + 1) * s ^ 11 := by
      calc
        _ ≤ ∑ p ∈ mixedRows a e r, (displacementGrids (rowRelative f hf p)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ mixedRows a e r, Fintype.card K * (2 ^ (m.gcd r.val) - 1) :=
          sum_le_sum fun p hp => bucket_grid_count hK a b e ha r p hp
        _ = (mixedRows a e r).card * Fintype.card K * (2 ^ (m.gcd r.val) - 1) := by
          simp [mul_assoc]
        _ ≤ _ := mixed_bucket_bound hK a b e ha hs hΔ r (mem_filter.mp hr).2
    have hR : R.card ≤ m := by simpa using card_le_univ (s := R)
    have hsum : (R.biUnion grids).card ≤ 14 * (m + 1) ^ 2 * s ^ 11 := by
      calc
        _ ≤ ∑ r ∈ R, (grids r).card := card_biUnion_le
        _ ≤ ∑ _ ∈ R, 14 * (m + 1) * s ^ 11 := sum_le_sum hg
        _ = R.card * (14 * (m + 1) * s ^ 11) := by simp
        _ ≤ (m + 1) * (14 * (m + 1) * s ^ 11) :=
          Nat.mul_le_mul_right _ (hR.trans (Nat.le_succ m))
        _ = _ := by ring
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hB hsum))

/-- The frozen all-degrees semilinear square bound. -/
theorem statement_proof : statement.{u} :=
  statement_of_translation_coverage translation_coverage

#print axioms statement_proof

end SemilinearSquare
