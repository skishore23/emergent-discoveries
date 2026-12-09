import JointCycleBranches

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] {t : ℕ} [Fact t.Prime]

def goodSlope {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) : K :=
  ((z i).1.val / (z i).2.val) ^ t

def goodShift {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) : K :=
  ((z i).1.val - (z i).2.val) / (z i).2.val ^ t

omit [Fintype K] [Fact t.Prime] in
theorem goodSlope_ne_zero {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) :
    goodSlope (t := t) z i ≠ 0 :=
  pow_ne_zero _ (div_ne_zero (z i).1.property (z i).2.property)

omit [Fintype K] [Fact t.Prime] in
theorem good_step_iff {l : ℕ} (z : Fin l → Alphabet K × Alphabet K)
    (a : Fin l → Alphabet K) (i : Fin l) :
    rowMap t (a i) (z i).1.val = rowMap t (a (next i)) (z i).2.val ↔
      (a (next i)).val = goodSlope (t := t) z i * (a i).val + goodShift (t := t) z i := by
  unfold rowMap goodSlope goodShift
  rw [div_pow, div_mul_eq_mul_div, ← add_div, eq_div_iff (pow_ne_zero _ (z i).2.property)]
  constructor <;> intro h <;> linear_combination -h

def GoodRows {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) :=
  {a : Fin l → Alphabet K // (∀ i, Good t (a i)) ∧
    ∀ i, (a (next i)).val = goodSlope (t := t) z i * (a i).val + goodShift (t := t) z i}

/-- The all-good recurrence lifts to the literal ordered fiber. The right
label is uniquely determined by its first incident edge. -/
noncomputable def goodRowsEquiv {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) :
    Branch (t := t) (fun _ => True) z ≃ GoodRows (t := t) z where
  toFun p := ⟨p.1.1, fun i => (p.2.2 i).mpr trivial, fun i => by
    have he := congrFun p.2.1 i
    have h₁ := (localTable_good_iff ((p.2.2 i).mpr trivial)).mp (congrArg Prod.fst he)
    have h₂ := (localTable_good_iff ((p.2.2 (next i)).mpr trivial)).mp (congrArg Prod.snd he)
    exact (good_step_iff z p.1.1 i).mp (h₁.trans h₂.symm)⟩
  invFun a := by
    let y (i : Fin l) : Alphabet K := ⟨rowMap t (a.1 i) (z i).1.val,
      fun hz => (z i).1.property (a.2.1 i (hz.trans (rowMap_zero (a.1 i)).symm))⟩
    refine ⟨(a.1, y), funext fun i => Prod.ext ?_ ?_, fun i => iff_true_intro (a.2.1 i)⟩
    · exact (localTable_good_iff (a.2.1 i)).mpr rfl
    · exact (localTable_good_iff (a.2.1 (next i))).mpr
        ((good_step_iff z a.1 i).mpr (a.2.2 i)).symm
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => Subtype.ext ?_)
    exact (localTable_good_iff ((p.2.2 i).mpr trivial)).mp (congrArg Prod.fst (congrFun p.2.1 i))
  right_inv _ := rfl

def GoodRoot {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K) :=
  {x : K // walk (periodic (goodSlope (t := t) z)) (periodic (goodShift (t := t) z)) x (l + 1) = x ∧
    ∀ i, ∃ h : trajectory (goodSlope (t := t) z) (goodShift (t := t) z) x i ≠ 0,
      Good t ⟨_, h⟩}

/-- An exact parametrization of the all-good fiber by roots satisfying the row guards. -/
noncomputable def goodRootEquiv {l : ℕ} (z : Fin (l + 1) → Alphabet K × Alphabet K) :
    Branch (t := t) (fun _ => True) z ≃ GoodRoot (t := t) z := by
  classical
  let a := goodSlope (t := t) z
  let b := goodShift (t := t) z
  let eqv := trajectoryEquiv a b
  apply (goodRowsEquiv z).trans
  refine
    { toFun := fun p => ?_
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let v := fun i => (p.1 i).val
    have hv : ∀ i, v (next i) = a i * v i + b i := p.2.2
    refine ⟨v 0, (eqv ⟨v, hv⟩).2, fun i => ?_⟩
    have he := congrFun (trajectory_unique a b v hv) i
    change ∃ h : trajectory a b (v 0) i ≠ 0, Good t ⟨_, h⟩
    rw [← he]
    exact ⟨(p.1 i).property, p.2.1 i⟩
  · let v := eqv.symm ⟨x.1, x.2.1⟩
    exact ⟨fun i => ⟨v.1 i, Classical.choose (x.2.2 i)⟩,
      fun i => Classical.choose_spec (x.2.2 i), v.2⟩
  · intro p
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact (congrFun (trajectory_unique a b (fun i => (p.1 i).val) p.2.2) i).symm
  · intro x
    apply Subtype.ext
    exact walk_zero _ _ _

theorem goodBranch_card_le_one_of_return_slope_ne_one {l : ℕ}
    (z : Fin (l + 1) → Alphabet K × Alphabet K)
    (h : (prefixCoeffs (periodic (goodSlope (t := t) z))
        (periodic (goodShift (t := t) z)) (l + 1)).1 ≠ 1) :
    Nat.card (Branch (t := t) (fun _ => True) z) ≤ 1 := by
  rw [Nat.card_congr (goodRootEquiv z)]
  have : Subsingleton (GoodRoot (t := t) z) :=
    ⟨fun x y => Subtype.ext (affine_fixed_unique h x.2.1 y.2.1)⟩
  simpa using Nat.card_le_card_of_injective (fun _ : GoodRoot (t := t) z => ()) (fun _ _ _ => Subsingleton.elim _ _)

end JointCycle
