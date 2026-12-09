import SemilinearSquareArithmetic
import SemilinearSquareIncidenceMoments
import SemilinearSquareRelatives
import SemilinearSquareCollisions
import SemilinearSquareTranslations

open Finset

namespace SemilinearSquare

/-- In the small-deficit regime, the actual ordered image controls both the
duplicate-row budget and the ordered two-point collision count. -/
theorem square_collision_budgets {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (hK : Fintype.card K = 2 ^ m)
    (a b : K → K) (e : K → Fin m) (ha : ∀ x, a x ≠ 0)
    (hΔ : deficit (localTable a b e) ≤ 3 * Fintype.card K ^ 3) :
    let f := localTable a b e
    let hf := row_injective a b e ha
    let q := Fintype.card K
    let L := Fintype.card (Distinct K)
    let T := relatives f hf
    let S := T ×ˢ (univ : Finset (Distinct K))
    L + 1 - T.card ≤ 8 * q ∧
      (orderedCollisions S relativeOutput).card ≤ 3 * m * q ^ 3 := by
  dsimp only
  let f := localTable a b e
  let hf := row_injective a b e ha
  let q := Fintype.card K
  let L := Fintype.card (Distinct K)
  let T := relatives f hf
  let S := T ×ˢ (univ : Finset (Distinct K))
  let I := S.image relativeOutput
  let E := S.card - I.card
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcard : (image f).card ≤ q ^ 4 := by
    unfold image
    exact card_image_le.trans_eq (by simp [q]; ring)
  have hI : (image f).card + deficit f = q ^ 4 := by
    change (image f).card + (q ^ 4 - (image f).card) = q ^ 4
    omega
  have hd : I = distinctImage f := (distinctImage_eq f hf).symm
  have hS : S.card = L * T.card := by simp [S, L, mul_comm]
  have hE : I.card + E = S.card := by
    have hle : I.card ≤ S.card := card_image_le
    dsimp [E]
    omega
  have hfit : (image f).card + E ≤ q ^ 2 + L * T.card := by
    have hr := repeatedImage_card_le f hf
    rw [image_partition, add_right_comm, ← hd, hE, hS, add_comm]
    exact Nat.add_le_add_right hr _
  obtain ⟨hdups, hEΔ⟩ := cubic_duplicate_budget hq card_distinct hI
    (relatives_card_le f hf) hfit hΔ
  refine ⟨hdups, ?_⟩
  obtain ⟨tag, htag⟩ := relatives_have_exponent hK a b e ha
  have hp := incidence_collision_budget T tag
    (fun h hh => by obtain ⟨A, B, _, hEq⟩ := htag h hh; exact ⟨A, B, hEq⟩)
  change (orderedCollisions S relativeOutput).card ≤ _
  rw [card_orderedCollisions]
  exact hp.trans (show m * E ≤ 3 * m * q ^ 3 from
    (Nat.mul_le_mul_left m (hEΔ.trans hΔ)).trans_eq (by ring))


/-- The exact frozen statement follows from bounding the realized translation patterns
after excluding the contribution of a single orientation of every constant-offset pair. -/
theorem statement_of_translation_coverage
    (coverage : ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
      (m s : ℕ) (a b : K → K) (e : K → Fin m),
      Fintype.card K = 2 ^ m → (∀ x, a x ≠ 0) → Fintype.card K ≤ s ^ 4 →
      deficit (localTable a b e) ≤ 3 * Fintype.card K ^ 3 →
      ∃ B : Finset (K × K),
        (∀ p ∈ B, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ B ∧
          ∃ c : K, ∀ y, localTable a b e p.2 y = localTable a b e p.1 y + c) ∧
        (translationPatterns ∩ image (localTable a b e)).card ≤
          B.card * Fintype.card (Distinct K) + 14 * (m + 1) ^ 2 * s ^ 11) :
    statement.{u} := by
  refine ⟨21, ?_⟩
  intro m q K _ _ _ _ a b e s hq hm ha hs
  subst q
  let f := localTable a b e
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_cases hΔ : deficit f ≤ 3 * q ^ 3
  · obtain ⟨B, hB, hC⟩ := coverage K m s a b e hm ha hs hΔ
    let hf := row_injective a b e ha
    have hcard : (image f).card ≤ q ^ 4 := by
      unfold image
      exact card_image_le.trans_eq (by simp [q]; ring)
    have hI : (image f).card + deficit f = q ^ 4 := by
      change (image f).card + (q ^ 4 - (image f).card) = q ^ 4
      omega
    exact finish_translation_bound hq2 hs card_distinct hI
      (image_card_add_duplicates_le f hf B hB)
      (translation_capacity_of_coverage f hf _ _ hC) le_rfl
  · change 5 * q ^ 3 ≤ 2 * deficit f + _
    omega


/-- Any two large disjoint norm-one buckets with the audited agreement sizes
force the needed squared bound through the original ordered collision count. -/
theorem bucket_square_of_cross_agreements {K : Type*} [Fintype K] [DecidableEq K]
    (T U V : Finset (K ≃ K)) (hU : U ⊆ T) (hV : V ⊆ T) (hUV : Disjoint U V)
    (q Q W : ℕ) (hq : Fintype.card K = q) (hq0 : 1 ≤ q) (hQ : 1 ≤ Q)
    (hWU : W ≤ U.card) (hWV : W ≤ V.card) (hlarge : 2 * q ≤ W)
    (hUU : ∀ h ∈ U, ∀ k ∈ U, h ≠ k →
      agreement (fun (w : K ≃ K) x => w x) h k ≤ 1)
    (hVV : ∀ h ∈ V, ∀ k ∈ V, h ≠ k →
      agreement (fun (w : K ≃ K) x => w x) h k ≤ 1)
    (hcross : ∀ h ∈ U, ∀ k ∈ V,
      agreement (fun (w : K ≃ K) x => w x) h k = 0 ∨
      agreement (fun (w : K ≃ K) x => w x) h k = Q) :
    (Q - 1) * W ^ 2 ≤ 2 *
      (orderedCollisions (T ×ˢ (univ : Finset (Distinct K))) relativeOutput).card := by
  let P := (orderedCollisions (T ×ˢ (univ : Finset (Distinct K))) relativeOutput).card
  let g (w : K ≃ K) (x : K) := w x
  let z := Real.sqrt ((U.card : ℝ) * V.card)
  have hWz : (W : ℝ) ≤ z := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show W ^ 2 ≤ U.card * V.card from by rw [pow_two]; exact Nat.mul_le_mul hWU hWV)
  have hpoint := cross_agreement_lower g U V (hq ▸ hq0) hUU hVV
  rw [hq] at hpoint
  have hpoint' : z ^ 2 - ((q : ℝ) - 1) * z ≤
      ∑ h ∈ U, ∑ k ∈ V, (agreement g h k : ℝ) := by
    dsimp [z]
    rw [Real.sq_sqrt (by positivity)]
    exact hpoint
  have hpair := cross_agreement_pairs_le T U V hU hV hUV
  have he : (Q - 1) * (∑ h ∈ U, ∑ k ∈ V, agreement g h k) =
      ∑ h ∈ U, ∑ k ∈ V, agreement g h k * (agreement g h k - 1) := by
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro h hh
    apply sum_congr rfl
    intro k hk
    rcases hcross h hh k hk with he | he
    · change agreement g h k = 0 at he
      simp [he]
    · change agreement g h k = Q at he
      simp [he, mul_comm]
  change _ ≤ P at hpair
  have hp : ((Q : ℝ) - 1) * (∑ h ∈ U, ∑ k ∈ V, (agreement g h k : ℝ)) ≤ P := by
    exact_mod_cast (show (Q - 1) * (∑ h ∈ U, ∑ k ∈ V, agreement g h k) ≤ P from he.trans_le hpair)
  exact bucket_square_of_agreement hQ hlarge hWz
    ((mul_le_mul_of_nonneg_left hpoint' (by exact_mod_cast Nat.zero_le (Q - 1))).trans hp)

end SemilinearSquare
