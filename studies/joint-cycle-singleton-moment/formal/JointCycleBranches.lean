import JointCycleField
import JointCycleAffine

open Finset

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] {t : ℕ} [Fact t.Prime]

theorem rowLabel_eq_of_status {a b y : Alphabet K} (hs : Good t a ↔ Good t b)
    (he : localTable t a y = localTable t b y) : a = b := by
  apply Subtype.ext
  by_cases ha : Good t a
  · have hb := hs.mp ha
    have h₁ := (localTable_good_iff ha).mp he
    have h₂ := (localTable_good_iff (y := y) hb).mp rfl
    have hh := h₁.trans h₂.symm
    unfold rowMap at hh
    exact mul_left_injective₀ (pow_ne_zero _ (localTable t b y).property)
      (add_left_cancel hh)
  · have hb := fun hb => ha (hs.mpr hb)
    exact mul_left_injective₀ y.property
      (by simpa only [localTable_bad_val ha, localTable_bad_val hb] using (congrArg Subtype.val he))

theorem good_passage {a y z u v : Alphabet K} (ha : Good t a)
    (hu : localTable t a y = u) (hv : localTable t a z = v) :
    z.val = (v.val / u.val) ^ t * (y.val - u.val) + v.val := by
  have h₁ := (localTable_good_iff ha).mp hu
  have h₂ := (localTable_good_iff ha).mp hv
  unfold rowMap at h₁ h₂
  rw [← h₁, ← h₂, add_sub_cancel_left, div_pow]
  field_simp [pow_ne_zero t u.property]
  ring

theorem bad_passage {a y z u v : Alphabet K} (ha : ¬ Good t a)
    (hu : localTable t a y = u) (hv : localTable t a z = v) :
    z.val = (v.val / u.val) * y.val := by
  have h₁ := congrArg Subtype.val hu
  have h₂ := congrArg Subtype.val hv
  rw [localTable_bad_val ha] at h₁ h₂
  rw [← h₁, ← h₂]
  field_simp [a.property, y.property]

/-- Through the row at i+1, the incoming edge is the second entry at i
and the outgoing edge is the first entry at i+1. -/
def rightSlope {l : ℕ} (G : Fin l → Prop) [DecidablePred G]
    (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) : K :=
  let r := (z (next i)).1.val / (z i).2.val
  if G (next i) then r ^ t else r

def rightShift {l : ℕ} (G : Fin l → Prop) [DecidablePred G]
    (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) : K :=
  if G (next i) then (z (next i)).1.val - rightSlope (t := t) G z i * (z i).2.val else 0

omit [Fintype K] [Fact t.Prime] in
theorem rightSlope_ne_zero {l : ℕ} (G : Fin l → Prop) [DecidablePred G]
    (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) :
    rightSlope (t := t) G z i ≠ 0 := by
  unfold rightSlope
  split
  · exact pow_ne_zero _ (div_ne_zero (z (next i)).1.property (z i).2.property)
  · exact div_ne_zero (z (next i)).1.property (z i).2.property

theorem right_trajectory {l : ℕ} (G : Fin l → Prop) [DecidablePred G]
    (z : Fin l → Alphabet K × Alphabet K) (p : Assignment (Alphabet K) l)
    (hp : output (localTable t) p = z) (hG : ∀ i, Good t (p.1 i) ↔ G i) :
    ∀ i, (p.2 (next i)).val = rightSlope (t := t) G z i * (p.2 i).val +
      rightShift (t := t) G z i := by
  intro i
  have hu : localTable t (p.1 (next i)) (p.2 i) = (z i).2 :=
    congrArg Prod.snd (congrFun hp i)
  have hv : localTable t (p.1 (next i)) (p.2 (next i)) = (z (next i)).1 :=
    congrArg Prod.fst (congrFun hp (next i))
  by_cases h : G (next i)
  · have he := good_passage ((hG (next i)).mpr h) hu hv
    simp only [rightSlope, rightShift, ite_eq_left h]
    linear_combination he
  · simpa [rightSlope, rightShift, h] using bad_passage (fun hh => h ((hG (next i)).mp hh)) hu hv

def Branch {l : ℕ} (G : Fin l → Prop) (z : Fin l → Alphabet K × Alphabet K) :=
  {p : Assignment (Alphabet K) l // output (localTable t) p = z ∧
    ∀ i, Good t (p.1 i) ↔ G i}

theorem branch_eq_of_right_at {l : ℕ} (G : Fin (l + 1) → Prop) [DecidablePred G]
    (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (p q : Branch (t := t) G z) (j : Fin (l + 1)) (he : p.1.2 j = q.1.2 j) : p = q := by
  let a := rightSlope (t := t) G z
  let b := rightShift (t := t) G z
  let x i := (p.1.2 i).val
  let y i := (q.1.2 i).val
  have hx := trajectory_unique a b x (right_trajectory G z p.1 p.2.1 p.2.2)
  have hy := trajectory_unique a b y (right_trajectory G z q.1 q.2.1 q.2.2)
  have he' : x j = y j := congrArg Subtype.val he
  rw [hx, hy] at he'
  have hroot : x 0 = y 0 := walk_injective (periodic a) (periodic b) j.val
    (fun _ _ => rightSlope_ne_zero G z _) he'
  have hxy : x = y := by rw [hx, hy, hroot]
  have hright : p.1.2 = q.1.2 := funext fun i => Subtype.ext (congrFun hxy i)
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) hright
  apply rowLabel_eq_of_status ((p.2.2 i).trans (q.2.2 i).symm)
  have h₁ := congrArg Prod.fst (congrFun p.2.1 i)
  have h₂ := congrArg Prod.fst (congrFun q.2.1 i)
  change localTable t (p.1.1 i) (p.1.2 i) = _ at h₁
  rw [hright] at h₁
  exact h₁.trans h₂.symm

theorem branch_card_le_badRows {l : ℕ} (G : Fin (l + 1) → Prop) [DecidablePred G]
    (z : Fin (l + 1) → Alphabet K × Alphabet K) (j : Fin (l + 1)) (hj : ¬ G j) :
    Nat.card (Branch (t := t) G z) ≤ Nat.card {a : Alphabet K // ¬ Good t a} := by
  apply Nat.card_le_card_of_injective
    (fun p : Branch (t := t) G z => (⟨p.1.1 j, fun hg => hj ((p.2.2 j).mp hg)⟩ :
      {a : Alphabet K // ¬ Good t a}))
  intro p q he
  have hj' := congrArg Subtype.val he
  change p.1.1 j = q.1.1 j at hj'
  have h₁ := congrArg Prod.fst (congrFun p.2.1 j)
  have h₂ := congrArg Prod.fst (congrFun q.2.1 j)
  change localTable t (p.1.1 j) (p.1.2 j) = _ at h₁
  rw [hj'] at h₁
  exact branch_eq_of_right_at G z p q j (localTable_row_injective _ (h₁.trans h₂.symm))

theorem branch_card_le_one_of_return_slope_ne_one
    {l : ℕ} (G : Fin (l + 1) → Prop) [DecidablePred G]
    (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (h : (prefixCoeffs (periodic (rightSlope (t := t) G z))
          (periodic (rightShift (t := t) G z)) (l + 1)).1 ≠ 1) :
    Nat.card (Branch (t := t) G z) ≤ 1 := by
  let a := rightSlope (t := t) G z
  let b := rightShift (t := t) G z
  have hr (p : Branch (t := t) G z) :=
    ((trajectoryEquiv a b) ⟨fun i => (p.1.2 i).val,
      right_trajectory G z p.1 p.2.1 p.2.2⟩).2
  have : Subsingleton (Branch (t := t) G z) := ⟨fun p q =>
    branch_eq_of_right_at G z p q 0 (Subtype.ext (affine_fixed_unique h (hr p) (hr q)))⟩
  simpa using Nat.card_le_card_of_injective (fun _ : Branch (t := t) G z => ()) (fun _ _ _ => Subsingleton.elim _ _)

end JointCycle
