module

public import Publication.Calibration.Clamp

@[expose] public section

open scoped BigOperators
open Finset
namespace Release.Coordinates

variable {m : ℕ}

def join (x : ℝ) (z : Vec (Tail m)) : Vec (Native m)
  | none => x
  | some i => z i

theorem aligned_pair (y : Vec (Native m)) (h0 : y none ≠ 0)
    (ht : ∀ i : Fin m, y (some (some i)) = 0) :
    let s := y none
    let t := y (some none)
    let norm := √(s^2+t^2)
    rotate (s/norm) (t/norm) y = join norm 0 := by
  dsimp
  let s := y none
  let t := y (some none)
  have hp : 0 < s^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  have hn := (Real.sqrt_pos.2 hp).ne'
  have hs := Real.sq_sqrt hp.le
  funext i
  cases i with
  | none =>
    change s/√(s^2+t^2)*s+t/√(s^2+t^2)*t = √(s^2+t^2)
    field_simp
    nlinarith only [hs]
  | some i =>
    cases i with
    | none =>
      change -(t/√(s^2+t^2))*s+s/√(s^2+t^2)*t = 0
      field_simp
      ring
    | some i => exact ht i

theorem rotateMat_forward_inverse (u v : ℝ) (hn : u^2+v^2=1) (R : Mat (Native m)) :
    rotateMat u v (rotateMat u (-v) R) = R := by
  simpa using rotateMat_inverse u (-v) (by simpa using hn) R

private theorem assembled_energy (a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m))
    (y : Vec (Native m)) :
    dot y (mv (assemble a c B) y) =
    a*(y none)^2 + 2*(y none)*dot c (fun i => y (some i)) +
      dot (fun i => y (some i)) (mv B (fun i => y (some i))) := by
  have top : mv (assemble a c B) y none =
      a*y none + dot c (fun i => y (some i)) := by
    unfold mv dot
    rw [Fintype.sum_option]
    rfl
  have bottom (i : Tail m) : mv (assemble a c B) y (some i) =
      c i*y none + mv B (fun j => y (some j)) i := by
    unfold mv dot
    rw [Fintype.sum_option]
    rfl
  rw [show dot y (mv (assemble a c B) y) =
      y none*mv (assemble a c B) y none +
        ∑ i : Tail m, y (some i)*mv (assemble a c B) y (some i) by
          unfold dot
          rw [Fintype.sum_option],top]
  simp_rw [bottom,mul_add,sum_add_distrib]
  have h : (∑ i : Tail m, y (some i)*(c i*y none)) =
      dot c (fun i => y (some i))*y none := by
    unfold dot
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  rw [h]
  change _ + (_ + dot (fun i => y (some i)) (mv B (fun i => y (some i)))) = _
  ring

theorem assembled_positive (a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m)) :
    positive (assemble a c B) ↔ blockPositive a c B := by
  constructor
  · intro h x z nz
    have hj : join x z ≠ 0 := by
      intro e
      rcases nz with hx | hz
      · exact hx (congrFun e none)
      · exact hz (funext fun i => congrFun e (some i))
    simpa only [assembled_energy,join] using h (join x z) hj
  · intro h y hy
    rw [assembled_energy]
    apply h
    by_contra! e
    apply hy
    funext i
    cases i with
    | none => exact e.1
    | some i => exact congrFun e.2 i

theorem assembled_symmetric (a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m)) :
    sym (assemble a c B) ↔ sym B := by
  constructor
  · intro h i j
    exact h (some i) (some j)
  · intro h i j
    cases i with
    | none => cases j <;> rfl
    | some i =>
      cases j with
      | none => rfl
      | some j => exact h i j

/-- The lifted native law is a bijective coordinate representation of
the smaller fixed-diagonal fiber, with all full measurements. -/
theorem native_lift_fiber {T : Type*} (u v a : ℝ) (hn : u^2+v^2=1)
    (hv : v ≠ 0) (ha : 0 < a) (c : Vec (Tail m)) (B₀ S : Mat (Tail m))
    (y g : T → Vec (Native m)) :
    (sym (nativeLift u v a c S) ∧ positive (nativeLift u v a c S) ∧
      diag (nativeLift u v a c S) = diag (rotateMat u (-v) (assemble a c B₀)) ∧
      ∀ t, mv (nativeLift u v a c S) (y t) = g t) ↔
    (sym S ∧ positive S ∧ diag S = (fun i => diag B₀ i-c i*c i/a) ∧
      ∀ t, (rotate u v (y t)) none =
        ((rotate u v (g t)) none-dot c (fun i => rotate u v (y t) (some i)))/a ∧
      mv S (fun i => rotate u v (y t) (some i)) =
        reducedForce a (rotate u v (g t) none) c (fun i => rotate u v (g t) (some i))) := by
  have hn' : u^2+(-v)^2=1 := by simpa using hn
  have sy : sym (nativeLift u v a c S) ↔ sym (assemble a c (liftBlock a c S)) := by
    constructor
    · intro h
      have e := symmetry_forward u v _ h
      unfold nativeLift at e
      rwa [rotateMat_forward_inverse u v hn] at e
    · exact symmetry_forward u (-v) _
  have meas (t : T) : mv (nativeLift u v a c S) (y t) = g t ↔
      blockResponse a c (liftBlock a c S) (rotate u v (y t) none)
        (fun i => rotate u v (y t) (some i)) (rotate u v (g t) none)
        (fun i => rotate u v (g t) (some i)) := by
    rw [native_response_iff u v hn]
    unfold nativeLift
    rw [rotateMat_forward_inverse u v hn,assembled_response]
  have pos : positive (nativeLift u v a c S) ↔
      blockPositive a c (liftBlock a c S) :=
    (positive_rotate_iff u (-v) hn' _).trans (assembled_positive _ _ _)
  rw [sy,assembled_symmetric,pos,native_lift_diag_iff u v a hv]
  simp only [meas, block_measurement_iff a ha.ne', schur_lift]
  rw [block_positive_iff a ha, schur_lift, ← schur_sym_iff a c,schur_lift]

theorem first_column (u v n : ℝ) (hn : u^2+v^2=1) (nz : n ≠ 0)
    (R : Mat (Native m)) (y g : Vec (Native m))
    (aligned : rotate u v y = join n 0) (measured : mv R y = g) :
    ∀ i, rotateMat u v R i none = rotate u v g i/n := by
  intro i
  have h := congrFun (matrix_measurement u v hn R y) i
  rw [aligned, measured] at h
  apply (eq_div_iff nz).mpr
  simpa [mv,dot,Fintype.sum_option,join] using h

theorem native_lift_recovers (u v : ℝ) (hn : u^2+v^2=1)
    (R : Mat (Native m)) (sr : sym R) :
    let A := rotateMat u v R
    let a := A none none
    let c := cross A
    nativeLift u v a c (schur a c (lower A)) = R := by
  dsimp
  unfold nativeLift
  rw [lift_schur, symmetric_assemble _ (symmetry_forward u v R sr),
    rotateMat_inverse u v hn]

theorem schur_recovers (u v a : ℝ) (hn : u^2+v^2=1) (c : Vec (Tail m))
    (S : Mat (Tail m)) :
    schur a c (lower (rotateMat u v (nativeLift u v a c S))) = S := by
  unfold nativeLift
  rw [rotateMat_forward_inverse u v hn]
  exact schur_lift a c S

theorem reference_clamp (u v : ℝ) (hn : u^2+v^2=1)
    (R₀ : Mat (Native m)) (sr : sym R₀) :
    let A := rotateMat u v R₀
    diag (rotateMat u (-v) (assemble (A none none) (cross A) (lower A))) = diag R₀ := by
  dsimp
  rw [symmetric_assemble _ (symmetry_forward u v R₀ sr), rotateMat_inverse u v hn]

theorem matching_first_has_lift (u v n : ℝ) (hn : u^2+v^2=1) (nz : n ≠ 0)
    (R₀ R : Mat (Native m)) (sr : sym R) (y g : Vec (Native m))
    (aligned : rotate u v y = join n 0)
    (h₀ : mv R₀ y = g) (h : mv R y = g) :
    let A₀ := rotateMat u v R₀
    let A := rotateMat u v R
    R = nativeLift u v (A₀ none none) (cross A₀)
      (schur (A₀ none none) (cross A₀) (lower A)) := by
  dsimp
  have c0 := first_column u v n hn nz R₀ y g aligned h₀
  have c1 := first_column u v n hn nz R y g aligned h
  have ca (i : Native m) : rotateMat u v R₀ i none = rotateMat u v R i none :=
    (c0 i).trans (c1 i).symm
  have cb : cross (rotateMat u v R₀) = cross (rotateMat u v R) :=
    funext fun i => ca (some i)
  rw [ca none,cb,native_lift_recovers u v hn R sr]

theorem positive_pivot (u v : ℝ) (hn : u^2+v^2=1) (R : Mat (Native m))
    (hp : positive R) : 0 < rotateMat u v R none none := by
  have hp' := (positive_rotate_iff u v hn R).mpr hp
  have nz : (join 1 (0 : Vec (Tail m))) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h none)
  simpa [dot,mv,join,Fintype.sum_option] using hp' _ nz

theorem conditioned_native_fiber {T : Type*} (u v n : ℝ) (hn : u^2+v^2=1)
    (hv : v ≠ 0) (nz : n ≠ 0) (R₀ R : Mat (Native m)) (d : Vec (Native m))
    (y g : T → Vec (Native m)) (first : T)
    (initial : observed R₀ d (y first) (g first))
    (aligned : rotate u v (y first) = join n 0) :
    let A := rotateMat u v R₀
    let a := A none none
    let c := cross A
    (sym R ∧ positive R ∧ diag R = d ∧ ∀ t, mv R (y t) = g t) ↔
    ∃ S, R = nativeLift u v a c S ∧ sym S ∧ positive S ∧
      diag S = (fun i => diag (lower A) i-c i*c i/a) ∧
      ∀ t, (rotate u v (y t)) none =
        ((rotate u v (g t)) none-dot c (fun i => rotate u v (y t) (some i)))/a ∧
      mv S (fun i => rotate u v (y t) (some i)) =
        reducedForce a (rotate u v (g t) none) c (fun i => rotate u v (g t) (some i)) := by
  dsimp
  let A := rotateMat u v R₀
  let a := A none none
  let c := cross A
  have ha : 0 < a := positive_pivot u v hn R₀ initial.2.1
  have ref : diag (rotateMat u (-v) (assemble a c (lower A))) = d :=
    (reference_clamp u v hn R₀ initial.1).trans initial.2.2.1
  have cert (S : Mat (Tail m)) := native_lift_fiber u v a hn hv ha c (lower A) S y g
  simp only [ref] at cert
  constructor
  · intro h
    let S := schur a c (lower (rotateMat u v R))
    have e : R = nativeLift u v a c S :=
      matching_first_has_lift u v n hn nz R₀ R h.1 (y first) (g first) aligned
        initial.2.2.2 (h.2.2.2 first)
    rw [e] at h
    exact ⟨S,e,(cert S).mp h⟩
  · rintro ⟨S,e,h⟩
    rw [e]
    exact (cert S).mpr h

end Release.Coordinates
