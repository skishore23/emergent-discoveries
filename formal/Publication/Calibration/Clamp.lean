module

public import Publication.Calibration.Coordinates

@[expose] public section

open scoped BigOperators
open Finset
namespace Release.Coordinates

variable {m : ℕ}

theorem native_diag_active0 (u v a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m)) :
    diag (rotateMat u (-v) (assemble a c B)) none =
      u^2*a-2*u*v*c none+v^2*B none none := by
  simp only [diag,rotateMat,rotate,assemble]
  ring

theorem native_diag_active1 (u v a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m)) :
    diag (rotateMat u (-v) (assemble a c B)) (some none) =
      v^2*a+2*u*v*c none+u^2*B none none := by
  simp only [diag,rotateMat,rotate,assemble]
  ring

theorem native_diag_tail (u v a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m)) (i : Fin m) :
    diag (rotateMat u (-v) (assemble a c B)) (some (some i)) = B (some i) (some i) :=
  rfl

/-- When a and c are fixed by the first response, the original clamp
diagonal is equivalent to the entire lower-block diagonal. -/
theorem native_diag_iff (u v a : ℝ) (hv : v ≠ 0) (c : Vec (Tail m)) (B B' : Mat (Tail m)) :
    diag (rotateMat u (-v) (assemble a c B)) =
      diag (rotateMat u (-v) (assemble a c B')) ↔ diag B = diag B' := by
  constructor
  · intro h
    funext i
    cases i with
    | none =>
      have h0 := congrFun h none
      have h1 := congrFun h (some none)
      rw [native_diag_active0,native_diag_active0] at h0
      rw [native_diag_active1,native_diag_active1] at h1
      exact (active_diag_iff u v a (c none) _ _ hv).mp ⟨h0,h1⟩
    | some i => exact congrFun h (some (some i))
  · intro h
    funext i
    cases i with
    | none =>
      rw [native_diag_active0,native_diag_active0]
      have hb : B none none = B' none none := congrFun h none
      rw [hb]
    | some i =>
      cases i with
      | none =>
        rw [native_diag_active1,native_diag_active1]
        have hb : B none none = B' none none := congrFun h none
        rw [hb]
      | some i => exact congrFun h (some i)

/-- A native lift from arbitrary lower Schur coordinates. The reference
lower block B₀ supplies the clamped diagonal, with a and c fixed. -/
noncomputable def nativeLift (u v a : ℝ) (c : Vec (Tail m)) (S : Mat (Tail m)) : Mat (Native m) :=
  rotateMat u (-v) (assemble a c (liftBlock a c S))

theorem native_lift_diag_iff (u v a : ℝ) (hv : v ≠ 0)
    (c : Vec (Tail m)) (B₀ S : Mat (Tail m)) :
    diag (nativeLift u v a c S) = diag (rotateMat u (-v) (assemble a c B₀)) ↔
      diag S = (fun i => diag B₀ i-c i*c i/a) := by
  unfold nativeLift
  rw [native_diag_iff u v a hv c]
  rw [schur_diag_iff a c (diag B₀)]
  rw [schur_lift]

end Release.Coordinates
