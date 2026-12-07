module

public import Publication.Calibration.Physics
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
open Finset
namespace Release

variable {ι : Type*} [Fintype ι]

private theorem schur_mv (a : ℝ) (c z : Vec ι) (B : Mat ι) (i : ι) :
    mv (schur a c B) z i = mv B z i - c i * dot c z / a := by
  unfold mv schur dot
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  calc
    _ = ∑ j, (c i*(c j*z j))*a⁻¹ := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← sum_mul, ← mul_sum, div_eq_mul_inv]

theorem block_measurement_iff (a : ℝ) (ha : a ≠ 0) (c : Vec ι) (B : Mat ι)
    (x : ℝ) (z : Vec ι) (f : ℝ) (g : Vec ι) :
    blockResponse a c B x z f g ↔
      x = (f-dot c z)/a ∧ mv (schur a c B) z = reducedForce a f c g := by
  unfold blockResponse
  have scalar : a*x+dot c z = f ↔ x = (f-dot c z)/a := by
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linarith
  rw [scalar]
  constructor
  · rintro ⟨hx, hv⟩
    refine ⟨hx, ?_⟩
    funext i
    rw [schur_mv]
    unfold reducedForce
    have h := hv i
    rw [hx] at h
    rw [sub_div, mul_sub] at h
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  · rintro ⟨hx, hv⟩
    refine ⟨hx, fun i => ?_⟩
    have h := congrFun hv i
    rw [schur_mv] at h
    unfold reducedForce at h
    rw [hx, sub_div, mul_sub]
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]

omit [Fintype ι] in
theorem schur_lift (a : ℝ) (c : Vec ι) (S : Mat ι) :
    schur a c (liftBlock a c S) = S := by
  funext i j
  unfold schur liftBlock
  ring

omit [Fintype ι] in
theorem lift_schur (a : ℝ) (c : Vec ι) (B : Mat ι) :
    liftBlock a c (schur a c B) = B := by
  funext i j
  unfold schur liftBlock
  ring

omit [Fintype ι] in
theorem schur_diag_iff (a : ℝ) (c d : Vec ι) (B : Mat ι) :
    diag B = d ↔ diag (schur a c B) = (fun i => d i-c i*c i/a) := by
  constructor
  · intro h
    funext i
    change diag B i - c i*c i/a = _
    rw [h]
  · intro h
    funext i
    have hi := congrFun h i
    change diag B i-c i*c i/a = d i-c i*c i/a at hi
    linarith

omit [Fintype ι] in
theorem schur_sym_iff (a : ℝ) (c : Vec ι) (B : Mat ι) :
    sym (schur a c B) ↔ sym B := by
  constructor <;> intro h i j
  · have e := h i j
    unfold schur at e
    rw [mul_comm (c j) (c i)] at e
    linarith
  · unfold schur
    rw [h i j, mul_comm (c i) (c j)]

private theorem schur_energy (a : ℝ) (ha : a ≠ 0) (c z : Vec ι) (B : Mat ι) (x : ℝ) :
    a*x^2 + 2*x*dot c z + dot z (mv B z) =
      a*(x + dot c z/a)^2 + dot z (mv (schur a c B) z) := by
  have hdot : dot z (mv (schur a c B) z) =
      dot z (mv B z) - (dot c z)^2/a := by
    conv_lhs => unfold dot
    simp only [schur_mv, mul_sub, sum_sub_distrib]
    congr 1
    unfold dot
    simp only [div_eq_mul_inv, pow_two]
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [hdot]
  field_simp
  ring

theorem block_positive_iff (a : ℝ) (ha : 0 < a) (c : Vec ι) (B : Mat ι) :
    blockPositive a c B ↔ positive (schur a c B) := by
  constructor
  · intro h z hz
    have h' := h (-(dot c z/a)) z (Or.inr hz)
    rw [schur_energy a ha.ne' c z B] at h'
    simpa using h'
  · intro h x z nonzero
    rw [schur_energy a ha.ne' c z B]
    by_cases hz : z = 0
    · have hx : x ≠ 0 := nonzero.resolve_right (fun h => h hz)
      subst z
      simpa [dot] using mul_pos ha (sq_pos_of_ne_zero hx)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (h z hz)

/-- Every force/velocity pair in any transcript translates, with the same
equivalence for past and future indices and without an inverse hypothesis. -/
theorem transcript_iff {T : Type*} (a : ℝ) (ha : a ≠ 0) (c : Vec ι) (B : Mat ι)
    (x f : T → ℝ) (z g : T → Vec ι) :
    (∀ t, blockResponse a c B (x t) (z t) (f t) (g t)) ↔
      (∀ t, x t = (f t-dot c (z t))/a ∧
        mv (schur a c B) (z t) = reducedForce a (f t) c (g t)) :=
  forall_congr' fun t => block_measurement_iff a ha c B (x t) (z t) (f t) (g t)

theorem block_fiber_iff {T : Type*} (a : ℝ) (ha : 0 < a) (c d : Vec ι)
    (B : Mat ι) (x f : T → ℝ) (z g : T → Vec ι) :
    (sym B ∧ blockPositive a c B ∧ diag B = d ∧
      ∀ t, blockResponse a c B (x t) (z t) (f t) (g t)) ↔
    (sym (schur a c B) ∧ positive (schur a c B) ∧
      diag (schur a c B) = (fun i => d i-c i*c i/a) ∧
      ∀ t, x t = (f t-dot c (z t))/a ∧
        mv (schur a c B) (z t) = reducedForce a (f t) c (g t)) := by
  rw [schur_sym_iff, ← block_positive_iff a ha, ← schur_diag_iff,
    ← transcript_iff a ha.ne']

/-- Every matrix in the reduced fiber lifts, including its future
full-velocity response for any fixed force, with the scalar reconstructed. -/
theorem reduced_fiber_lifts {T : Type*} (a : ℝ) (ha : 0 < a) (c d : Vec ι)
    (S : Mat ι) (x f : T → ℝ) (z g : T → Vec ι) :
    (sym S ∧ positive S ∧ diag S = (fun i => d i-c i*c i/a) ∧
      ∀ t, x t = (f t-dot c (z t))/a ∧ mv S (z t) = reducedForce a (f t) c (g t)) ↔
    (sym (liftBlock a c S) ∧ blockPositive a c (liftBlock a c S) ∧
      diag (liftBlock a c S) = d ∧
      ∀ t, blockResponse a c (liftBlock a c S) (x t) (z t) (f t) (g t)) := by
  have h := block_fiber_iff a ha c d (liftBlock a c S) x f z g
  rw [schur_lift] at h
  exact h.symm

end Release
