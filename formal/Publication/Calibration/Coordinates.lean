module

public import Publication.Calibration.Schur
public import Publication.Calibration.Support

@[expose] public section

open scoped BigOperators
open Finset
namespace Release.Coordinates

abbrev Tail (m : ℕ) := Option (Fin m)
abbrev Native (m : ℕ) := Option (Tail m)

variable {m : ℕ}

def rotate (u v : ℝ) (x : Vec (Native m)) : Vec (Native m)
  | none => u*x none+v*x (some none)
  | some none => -v*x none+u*x (some none)
  | some (some i) => x (some (some i))

def rotateMat (u v : ℝ) (R : Mat (Native m)) : Mat (Native m) :=
  fun i j => rotate u v (fun k => rotate u v (R k) j) i

def lower (R : Mat (Native m)) : Mat (Tail m) := fun i j => R (some i) (some j)
def cross (R : Mat (Native m)) : Vec (Tail m) := fun i => R (some i) none

def assemble (a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m)) : Mat (Native m)
  | none, none => a
  | none, some j => c j
  | some i, none => c i
  | some i, some j => B i j

theorem normalized_of_pair (s t : ℝ) (h : 0 < s^2+t^2) :
    (s/√(s^2+t^2))^2 + (t/√(s^2+t^2))^2 = 1 := by
  have hs := Real.sq_sqrt h.le
  have hn := (Real.sqrt_pos.2 h).ne'
  field_simp
  linarith

theorem rotate_inverse (u v : ℝ) (hn : u^2+v^2=1) (x : Vec (Native m)) :
    rotate u (-v) (rotate u v x) = x := by
  funext i
  cases i with
  | none =>
    simp only [rotate]
    calc
      _ = (u^2+v^2)*x none := by ring
      _ = _ := by rw [hn,one_mul]
  | some i =>
    cases i with
    | none =>
      simp only [rotate]
      calc
        _ = (u^2+v^2)*x (some none) := by ring
        _ = _ := by rw [hn,one_mul]
    | some i => rfl

theorem rotate_forward_inverse (u v : ℝ) (hn : u^2+v^2=1) (x : Vec (Native m)) :
    rotate u v (rotate u (-v) x) = x := by
  simpa using rotate_inverse u (-v) (by simpa using hn) x

theorem rotate_dot (u v : ℝ) (hn : u^2+v^2=1) (x y : Vec (Native m)) :
    dot (rotate u v x) (rotate u v y) = dot x y := by
  unfold dot
  simp only [Fintype.sum_option, rotate]
  calc
    _ = (u^2+v^2)*(x none*y none+x (some none)*y (some none)) +
      ∑ i : Fin m, x (some (some i))*y (some (some i)) := by ring
    _ = _ := by rw [hn,one_mul,add_assoc]

private theorem rotate_rows (u v : ℝ) (R : Mat (Native m)) (x : Vec (Native m)) (i : Native m) :
    dot (fun j => rotate u v (fun k => R k j) i) x =
      rotate u v (mv R x) i := by
  cases i with
  | none =>
    simp only [rotate,mv,dot,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  | some i =>
    cases i with
    | none => simp only [rotate,mv,dot,add_mul,sum_add_distrib,mul_assoc,mul_sum]
    | some i => rfl

private theorem rotate_commute (u v s t : ℝ) (R : Mat (Native m)) (i j : Native m) :
    rotate u v (fun k => rotate s t (R k) j) i =
    rotate s t (fun k => rotate u v (fun l => R l k) i) j := by
  cases i with
  | none =>
    cases j with
    | none => simp only [rotate]; ring
    | some j =>
      cases j with
      | none => simp only [rotate]; ring
      | some j => rfl
  | some i =>
    cases i with
    | none =>
      cases j with
      | none => simp only [rotate]; ring
      | some j =>
        cases j with
        | none => simp only [rotate]; ring
        | some j => rfl
    | some i => rfl

theorem matrix_measurement (u v : ℝ) (hn : u^2+v^2=1)
    (R : Mat (Native m)) (x : Vec (Native m)) :
    mv (rotateMat u v R) (rotate u v x) = rotate u v (mv R x) := by
  funext i
  unfold rotateMat
  change dot (fun j => rotate u v (fun k => rotate u v (R k) j) i) (rotate u v x) = _
  simp_rw [rotate_commute u v u v R i]
  rw [rotate_dot u v hn, rotate_rows]

theorem native_response_iff (u v : ℝ) (hn : u^2+v^2=1)
    (R : Mat (Native m)) (x f : Vec (Native m)) :
    mv R x = f ↔ mv (rotateMat u v R) (rotate u v x) = rotate u v f := by
  rw [matrix_measurement u v hn]
  constructor
  · intro h
    rw [h]
  · intro h
    have e := congrArg (rotate u (-v)) h
    simpa only [rotate_inverse u v hn] using e

theorem rotateMat_inverse (u v : ℝ) (hn : u^2+v^2=1) (R : Mat (Native m)) :
    rotateMat u (-v) (rotateMat u v R) = R := by
  funext i j
  unfold rotateMat
  simp_rw [rotate_commute u v u v R]
  simp_rw [rotate_inverse u v hn]

theorem symmetry_forward (u v : ℝ) (R : Mat (Native m)) (h : sym R) :
    sym (rotateMat u v R) := by
  intro i j
  unfold rotateMat
  rw [rotate_commute u v u v R i j]
  have step (k : Native m) : (fun l => R l k) = R k := funext (fun l => h l k)
  simp_rw [step]

theorem positive_rotate_iff (u v : ℝ) (hn : u^2+v^2=1) (R : Mat (Native m)) :
    positive (rotateMat u v R) ↔ positive R := by
  have energy (x : Vec (Native m)) :
      dot (rotate u v x) (mv (rotateMat u v R) (rotate u v x)) = dot x (mv R x) := by
    rw [matrix_measurement u v hn,rotate_dot u v hn]
  have nz (s t : ℝ) (h : s^2+t^2=1) (x : Vec (Native m)) (hx : x ≠ 0) :
      rotate s t x ≠ 0 := by
    intro hz
    have e := rotate_inverse s t h x
    rw [hz] at e
    apply hx
    rw [← e]
    funext i
    cases i with
    | none => simp [rotate]
    | some i => cases i <;> simp [rotate]
  constructor
  · intro h x hx
    rw [← energy]
    exact h _ (nz u v hn x hx)
  · intro h y hy
    have e := energy (rotate u (-v) y)
    rw [rotate_forward_inverse u v hn] at e
    rw [e]
    exact h _ (nz u (-v) (by simpa using hn) y hy)

theorem assembled_response (a : ℝ) (c : Vec (Tail m)) (B : Mat (Tail m))
    (y g : Vec (Native m)) :
    mv (assemble a c B) y = g ↔
      blockResponse a c B (y none) (fun i => y (some i)) (g none) (fun i => g (some i)) := by
  constructor
  · intro h
    exact ⟨by simpa [mv,dot,Fintype.sum_option,assemble] using congrFun h none,
      fun i => by simpa [mv,dot,Fintype.sum_option,assemble] using congrFun h (some i)⟩
  · rintro ⟨h0,h⟩
    funext i
    cases i with
    | none => simpa [mv,dot,Fintype.sum_option,assemble] using h0
    | some i => simpa [mv,dot,Fintype.sum_option,assemble] using h i

theorem symmetric_assemble (R : Mat (Native m)) (h : sym R) :
    assemble (R none none) (cross R) (lower R) = R := by
  funext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact h (some j) none
  | some i => cases j <;> rfl

theorem native_schur_measurement (u v : ℝ) (hn : u^2+v^2=1)
    (R : Mat (Native m)) (hr : sym R) (y g : Vec (Native m))
    (ha : rotateMat u v R none none ≠ 0) :
    let T := rotateMat u v R
    let a := T none none
    let c := cross T
    let B := lower T
    let Y := rotate u v y
    let G := rotate u v g
    mv R y = g ↔
      Y none = (G none-dot c (fun i => Y (some i)))/a ∧
      mv (schur a c B) (fun i => Y (some i)) =
        reducedForce a (G none) c (fun i => G (some i)) := by
  dsimp
  rw [native_response_iff u v hn, ← symmetric_assemble _ (symmetry_forward u v R hr),
    assembled_response]
  exact block_measurement_iff _ ha _ _ _ _ _ _

end Release.Coordinates
