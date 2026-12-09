import TraceShiftGeometry

namespace TraceShiftRelay

open Polynomial

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p] {c : K}

omit [Fintype K] in
theorem fixed_iff_mem_bot (x : K) :
    x ^ p = x ↔ x ∈ (⊥ : Subfield K) := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : (X ^ p - X : K[X]) ≠ 0 := by
    intro h
    have hd := natDegree_X_pow_sub_X (R := K) hp
    rw [h, natDegree_zero] at hd
    omega
  rw [← mem_primeSubfieldFinset (F := K) (x := x) p, ← Finset.mem_val,
    ← roots_X_pow_char_sub_X K p, mem_roots hn]
  simp [IsRoot, sub_eq_zero]

omit [Fintype K] in
theorem flat_iff (x : Fin (r + 1) → K) :
    Flat p c x ↔ ∀ i : Fin r, x i.succ - x 0 ∈ (⊥ : Subfield K) := by
  unfold Flat
  have h (j : Fin (r + 1)) :
      slope p c (x j) = slope p c (x 0) ↔ x j - x 0 ∈ (⊥ : Subfield K) := by
    rw [← fixed_iff_mem_bot (p := p), sub_pow_char]
    unfold slope
    constructor <;> intro h <;> linear_combination h
  constructor
  · exact fun hx i => (h _).mp (hx _)
  · intro hx j
    refine Fin.cases ?_ (fun i => (h _).mpr (hx i)) j
    rfl

def Rejected (p : ℕ) (c : K) (x : Fin (r + 1) → K) : Prop :=
  Flat p c x ∧ x 0 ≠ 0

/-- A rejected row is determined by its nonzero first entry and its prime-subfield differences. -/
def rejectedEquiv :
    { x : Fin (r + 1) → K // Rejected p c x } ≃
      { t : K // t ≠ 0 } × (Fin r → (⊥ : Subfield K)) where
  toFun x :=
    (⟨x.1 0, x.2.2⟩, fun i => ⟨x.1 i.succ - x.1 0, (flat_iff x.1).mp x.2.1 i⟩)
  invFun tv :=
    ⟨Fin.cons tv.1.1 (fun i => (tv.2 i : K) + tv.1.1), by
      refine ⟨(flat_iff _).mpr (fun i => ?_), ?_⟩
      · simp
      · exact tv.1.2⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  right_inv tv := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · funext i
      apply Subtype.ext
      simp

theorem canonical_card [Fintype { x : Fin (r + 1) → K // Canonical p c x }] :
    Fintype.card { x : Fin (r + 1) → K // Canonical p c x } =
      Fintype.card K ^ (r + 1) - (Fintype.card K - 1) * p ^ r := by
  classical
  let := Subfield.fintypeBot K p
  have h₁ : Fintype.card { t : K // t = 0 } = 1 :=
    Fintype.card_unique
  have h₂ := Fintype.card_subtype_compl (fun t : K => t = 0)
  rw [h₁] at h₂
  have he : { x : Fin (r + 1) → K // Canonical p c x } ≃
      { x : Fin (r + 1) → K // ¬ Rejected p c x } :=
    Equiv.subtypeEquivRight fun _ => by simp [Canonical, Rejected]
  rw [Fintype.card_congr he, Fintype.card_subtype_compl,
    Fintype.card_congr (rejectedEquiv (p := p) (c := c))]
  simp [h₂, Subfield.fintypeCard_bot (F := K) (p := p)]

def constantEquiv : { y : Fin (k + 1) → K // Constant y } ≃ K where
  toFun y := y.1 0
  invFun t := ⟨fun _ => t, fun _ => rfl⟩
  left_inv y := Subtype.ext (funext fun j => (y.2 j).symm)
  right_inv _ := rfl

omit [Field K] in
theorem nonconstant_card [Fintype { y : Fin (k + 1) → K // ¬ Constant y }] :
    Fintype.card { y : Fin (k + 1) → K // ¬ Constant y } =
      Fintype.card K ^ (k + 1) - Fintype.card K := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_congr constantEquiv]
  simp

end TraceShiftRelay
