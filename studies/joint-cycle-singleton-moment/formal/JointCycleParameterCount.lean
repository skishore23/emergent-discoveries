import JointCycleWeights
import JointCycleLinearWeights
import JointCycleHyperplane

open Finset

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {t : ℕ}

def PotentialSolutions {l : ℕ} (w : Fin (l + 1) → K) :=
  {p : Fin (l + 1) → Alphabet K // (p 0).val = 1 ∧
    ∑ i, ((p i).val - (p (next i)).val) * w i = 0}

def potentialSolutionsEquiv {l : ℕ} (w : Fin (l + 1) → K) :
    PotentialSolutions w ≃
      {x : Fin l → K // (∑ i, (w i.succ - w i.castSucc) * x i) = w (Fin.last l) - w 0 ∧
        ∀ i, x i ≠ 0} where
  toFun p := ⟨fun i => (p.1 i.succ).val,
    (weighted_cycle_equation (fun i => (p.1 i).val) w p.2.1).mp p.2.2,
    fun i => (p.1 i.succ).property⟩
  invFun x := by
    let p : Fin (l + 1) → Alphabet K := Fin.cons ⟨1, one_ne_zero⟩ (fun i => ⟨x.1 i, x.2.2 i⟩)
    refine ⟨p, rfl, (weighted_cycle_equation (fun i => (p i).val) w rfl).mpr ?_⟩
    simpa [p] using x.2.1
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Subtype.ext p.2.1.symm
    · rfl
  right_inv _ := rfl

theorem potentialSolutions_card_le {l : ℕ} (w : Fin (l + 1) → K) (h : ¬ ∀ i, w i = w 0) :
    Nat.card (PotentialSolutions w) ≤ Fintype.card K ^ (l - 1) := by
  obtain ⟨j, hj⟩ := nonconstant_weight_has_coefficient w h
  have hc := hyperplane_card (fun i => w i.succ - w i.castSucc) (w (Fin.last l) - w 0) j hj
  rw [Fintype.card_fin] at hc
  rw [Nat.card_congr (potentialSolutionsEquiv w), ← hc]
  exact Nat.card_le_card_of_injective
    (fun x => (⟨x.1, x.2.1⟩ : {x : Fin l → K // ∑ i, (w i.succ - w i.castSucc) * x i =
      w (Fin.last l) - w 0})) (fun _ _ he => Subtype.ext (congrArg (fun z => z.val) he))

theorem potentialSolutions_card_lower {l : ℕ} (hl : 2 ≤ l) (w : Fin (l + 1) → K)
    (hw : Function.Injective w) :
    Fintype.card K ^ (l - 1) ≤
      Nat.card (PotentialSolutions w) + l * Fintype.card K ^ (l - 2) := by
  obtain ⟨i, j, hij, hi, hj⟩ := distinct_weights_two_coefficients hl w hw
  have h := (nonzero_hyperplane_card_bounds (fun i : Fin l => w i.succ - w i.castSucc)
    (w (Fin.last l) - w 0) i j hij hi hj).2
  rw [Nat.card_congr (potentialSolutionsEquiv w)]
  simpa only [Fintype.card_fin] using h

omit [DecidableEq K] in
theorem potentialSolutions_card_constant {l : ℕ} (w : Fin (l + 1) → K) (h : ∀ i, w i = w 0) :
    Nat.card (PotentialSolutions w) = (Fintype.card K - 1) ^ l := by
  let e : PotentialSolutions w ≃ (Fin l → Alphabet K) :=
    { toFun := fun p i => p.1 i.succ
      invFun := fun y => ⟨Fin.cons ⟨1, one_ne_zero⟩ y, rfl, by
        apply (weighted_cycle_equation _ w rfl).mpr
        simp [h]⟩
      left_inv := fun p => Subtype.ext (funext fun i =>
        Fin.cases (Subtype.ext p.2.1.symm) (fun _ => rfl) i)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp [card_alphabet]

def weightedParametersEquiv {l : ℕ} :
    WeightedParameters K t l ≃
      Σ w : Fin (l + 1) → PowerWeights K t, PotentialSolutions (fun i => (w i).val.val) where
  toFun p := ⟨p.val.2, ⟨p.val.1, p.property⟩⟩
  invFun p := ⟨(p.2.val, p.1), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weightedParameters_card {l : ℕ} :
    Nat.card (WeightedParameters K t l) =
      ∑ w : Fin (l + 1) → PowerWeights K t,
        Nat.card (PotentialSolutions (fun i => (w i).val.val)) := by
  classical
  let : ∀ w : Fin (l + 1) → PowerWeights K t, Finite (PotentialSolutions (fun i => (w i).val.val)) := by
    intro w
    unfold PotentialSolutions
    infer_instance
  rw [Nat.card_congr weightedParametersEquiv, Nat.card_sigma]


private theorem noninjective_arrays_le {A : Type*} [Fintype A] [DecidableEq A] (l : ℕ) :
    ((univ : Finset (Fin (l + 1) → A)).filter (fun w => ¬ Function.Injective w)).card ≤
      (l + 1) ^ 2 * Fintype.card A ^ l := by
  classical
  let D := (univ : Finset (Fin (l + 1))).offDiag
  let E (ij : Fin (l + 1) × Fin (l + 1)) :=
    (univ : Finset (Fin (l + 1) → A)).filter (fun w => w ij.1 = w ij.2)
  have hsub : ((univ : Finset (Fin (l + 1) → A)).filter (fun w => ¬ Function.Injective w)) ⊆
      D.biUnion E := by
    intro w hw
    have hh := (mem_filter.mp hw).2
    unfold Function.Injective at hh
    push Not at hh
    obtain ⟨i, j, hij, hne⟩ := hh
    exact mem_biUnion.mpr ⟨(i, j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hne⟩,
      mem_filter.mpr ⟨mem_univ _, hij⟩⟩
  have hc (ij) (hij : ij ∈ D) : (E ij).card ≤ Fintype.card A ^ l := by
    have hne := (mem_offDiag.mp hij).2.2
    have hi : Function.Injective (fun (w : ↥(E ij)) (i : {i : Fin (l + 1) // i ≠ ij.1}) =>
        w.val i.val) := by
      intro w v he
      apply Subtype.ext
      funext i
      by_cases hi' : i = ij.1
      · subst i
        exact ((mem_filter.mp w.2).2).trans ((congrFun he ⟨ij.2, Ne.symm hne⟩).trans
          (mem_filter.mp v.2).2.symm)
      · exact congrFun he ⟨i, hi'⟩
    have h := Fintype.card_le_of_injective _ hi
    rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_subtype_compl
      (fun i : Fin (l + 1) => i = ij.1),
      Fintype.card_unique (α := {i : Fin (l + 1) // i = ij.1}), Fintype.card_fin,
      Nat.add_sub_cancel_right] at h
  have hD : D.card ≤ (l + 1) ^ 2 := by
    rw [offDiag_card, card_univ, Fintype.card_fin, pow_two]
    exact Nat.sub_le ..
  exact (card_le_card hsub).trans
    ((card_biUnion_le_card_mul D E _ hc).trans (Nat.mul_le_mul_right _ hD))

/-- A uniform finite lower count for the normalized potential/weight pairs. -/
theorem weightedParameters_lower {l : ℕ} (hl : 2 ≤ l) :
    let B := Nat.card (PowerWeights K t)
    let q := Fintype.card K
    B ^ (l + 1) * q ^ (l - 1) ≤ Nat.card (WeightedParameters K t l) +
      B ^ (l + 1) * (l * q ^ (l - 2)) + ((l + 1) ^ 2 * B ^ l) * q ^ (l - 1) := by
  classical
  let A := PowerWeights K t
  let B := Nat.card A
  let q := Fintype.card K
  let W : Finset (Fin (l + 1) → A) := univ
  let c (w : Fin (l + 1) → A) := Nat.card (PotentialSolutions (fun i => (w i).val.val))
  let d (w : Fin (l + 1) → A) := if Function.Injective w then 0 else q ^ (l - 1)
  have h (w : Fin (l + 1) → A) : q ^ (l - 1) ≤ c w + l * q ^ (l - 2) + d w := by
    by_cases hw : Function.Injective w
    · have h' : Function.Injective (fun i => (w i).val.val) :=
        fun i j he => hw (Subtype.ext (Units.ext he))
      simpa [d, hw, c, q] using potentialSolutions_card_lower hl _ h'
    · simp [d, hw]
  have hB : W.card = B ^ (l + 1) := by
    simp [W, B, Nat.card_eq_fintype_card]
  have hD : ∑ w ∈ W, d w ≤ ((l + 1) ^ 2 * B ^ l) * q ^ (l - 1) := by
    have hd (w : Fin (l + 1) → A) : d w =
        if ¬ Function.Injective w then q ^ (l - 1) else 0 := by
      by_cases hw : Function.Injective w <;> simp [d, hw]
    simp_rw [hd]
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (by
      simpa [B, Nat.card_eq_fintype_card, W] using noninjective_arrays_le (A := A) l)
  have H := sum_le_sum (s := W) (fun w _ => h w)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hB] at H
  change _ ≤ Nat.card (WeightedParameters K t l) +
    B ^ (l + 1) * (l * q ^ (l - 2)) + ((l + 1) ^ 2 * B ^ l) * q ^ (l - 1)
  rw [weightedParameters_card]
  exact H.trans (Nat.add_le_add_left hD _)


theorem weightedParameters_upper {l : ℕ} :
    let B := Nat.card (PowerWeights K t)
    let q := Fintype.card K
    Nat.card (WeightedParameters K t l) ≤
      B ^ (l + 1) * q ^ (l - 1) + B * (q - 1) ^ l := by
  classical
  dsimp only
  let A := PowerWeights K t
  let B := Nat.card A
  let q := Fintype.card K
  let C := (univ : Finset (Fin (l + 1) → A)).filter (fun w => ∀ i, w i = w 0)
  let W := (univ : Finset (Fin (l + 1) → A)).filter (fun w => ¬ ∀ i, w i = w 0)
  let c (w : Fin (l + 1) → A) := Nat.card (PotentialSolutions (fun i => (w i).val.val))
  have hC : C.card ≤ B := by
    change C.card ≤ Nat.card A
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun w : ↥C => w.val 0)
    intro w v he
    exact Subtype.ext (funext fun i => ((mem_filter.mp w.2).2 i).trans
      (he.trans (((mem_filter.mp v.2).2 i).symm)))
  have hW : W.card ≤ B ^ (l + 1) := by
    exact (card_le_card (filter_subset _ _)).trans_eq (by simp [Nat.card_eq_fintype_card, B])
  have hc : ∑ w ∈ C, c w ≤ B * (q - 1) ^ l := by
    calc
      _ ≤ ∑ _ ∈ C, (q - 1) ^ l := sum_le_sum fun w hw => by
        apply le_of_eq
        exact potentialSolutions_card_constant _ (fun i => congrArg (fun x : A => x.val.val)
          ((mem_filter.mp hw).2 i))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right ((q - 1) ^ l) hC
  have hw : ∑ w ∈ W, c w ≤ B ^ (l + 1) * q ^ (l - 1) := by
    calc
      _ ≤ ∑ _ ∈ W, q ^ (l - 1) := sum_le_sum fun w hw => by
        apply potentialSolutions_card_le
        intro he
        exact (mem_filter.mp hw).2 (fun i => Subtype.ext (Units.ext (he i)))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (q ^ (l - 1)) hW
  have he := sum_filter_add_sum_filter_not (s := univ) (p := fun w : Fin (l + 1) → A => ∀ i, w i = w 0) c
  change (∑ w ∈ C, c w) + (∑ w ∈ W, c w) = ∑ w, c w at he
  rw [weightedParameters_card]
  change (∑ w, c w) ≤ B ^ (l + 1) * q ^ (l - 1) + B * (q - 1) ^ l
  rw [← he, add_comm]
  exact Nat.add_le_add hw hc


variable [Fact t.Prime] [CharP K t]

/-- The finite upper bound before absorbing the all-equal weight contribution. -/
theorem identityReturn_upper {l : ℕ} (hK : Fintype.card K = t ^ 3) :
    let B := (t ^ 3 - 1) / (t - 1)
    let q := t ^ 3
    Nat.card {z : Fin (l + 1) → Alphabet K × Alphabet K // IdentityReturn (t := t) z} ≤
      (B ^ (l + 1) * q ^ (l - 1) + B * (q - 1) ^ l) * (t - 1) ^ (l + 1) := by
  dsimp only
  rw [identityReturn_card hK]
  apply Nat.mul_le_mul_right
  have h := weightedParameters_upper (K := K) (t := t) (l := l)
  dsimp only at h
  rwa [powerWeights_card hK, hK] at h

/-- The finite lower bound with the repeated-weight and zero-coordinate losses displayed. -/
theorem identityReturn_lower {l : ℕ} (hl : 2 ≤ l) (hK : Fintype.card K = t ^ 3) :
    let B := (t ^ 3 - 1) / (t - 1)
    let q := t ^ 3
    B ^ (l + 1) * q ^ (l - 1) * (t - 1) ^ (l + 1) ≤
      Nat.card {z : Fin (l + 1) → Alphabet K × Alphabet K // IdentityReturn (t := t) z} +
      (B ^ (l + 1) * (l * q ^ (l - 2)) + ((l + 1) ^ 2 * B ^ l) * q ^ (l - 1)) *
        (t - 1) ^ (l + 1) := by
  dsimp only
  rw [identityReturn_card hK, ← add_mul, ← add_assoc]
  apply Nat.mul_le_mul_right
  have h := weightedParameters_lower (K := K) (t := t) hl
  dsimp only at h
  rwa [powerWeights_card hK, hK] at h

end JointCycle
