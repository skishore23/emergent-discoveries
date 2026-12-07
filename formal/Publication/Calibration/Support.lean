module

public import Publication.Calibration.Physics

@[expose] public section

open scoped BigOperators
open Finset
namespace Release

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem row_two_support (R : Mat ι) (y : Vec ι) (i j k : ι)
    (h : twoSupport i j y) : mv R y k = R k i*y i + R k j*y j := by
  unfold mv dot
  rw [← sum_subset (show ({i,j} : Finset ι) ⊆ univ from subset_univ _)]
  · simp [h.1]
  · intro p _ hp
    have pi : p ≠ i := fun e => hp (by simp [e])
    have pj : p ≠ j := fun e => hp (by simp [e])
    simp [h.2.2.2 p pi pj]

/-- A hollow symmetric perturbation invisible to the first response
has a zero principal two-coordinate block. -/
theorem hollow_pair_vanish (D : Mat ι) (y : Vec ι) (i j : ι)
    (h : twoSupport i j y) (sy : sym D) (hd : diag D = 0) (hy : mv D y = 0) :
    D i i = 0 ∧ D i j = 0 ∧ D j i = 0 ∧ D j j = 0 := by
  have di : D i i = 0 := congrFun hd i
  have dj : D j j = 0 := congrFun hd j
  have row := congrFun hy i
  rw [row_two_support D y i j i h, di, zero_mul, zero_add] at row
  have dij : D i j = 0 := (mul_eq_zero.mp row).resolve_right h.2.2.1
  exact ⟨di,dij,(sy j i).trans dij,dj⟩

/-- The exact original observation determines the active principal block. -/
theorem observed_pair_eq (R T : Mat ι) (d y g : Vec ι) (i j : ι)
    (h : twoSupport i j y) (r : observed R d y g) (t : observed T d y g) :
    R i i = T i i ∧ R i j = T i j ∧ R j i = T j i ∧ R j j = T j j := by
  let D : Mat ι := fun p q => R p q - T p q
  have sy : sym D := fun p q => by simp only [D, r.1 p q, t.1 p q]
  have hd : diag D = 0 := by
    funext p
    change diag R p - diag T p = 0
    rw [r.2.2.1,t.2.2.1,sub_self]
  have hy : mv D y = 0 := by
    funext p
    change (∑ q, (R p q-T p q)*y q) = 0
    simp only [sub_mul,sum_sub_distrib]
    change mv R y p - mv T y p = 0
    rw [r.2.2.2,t.2.2.2,sub_self]
  obtain ⟨a,b,c,e⟩ := hollow_pair_vanish D y i j h sy hd hy
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b,sub_eq_zero.mp c,sub_eq_zero.mp e⟩

/-- The active coordinate rotation uses columns (u,v) and (-v,u).
For a normalized pair the transpose recovers both native coordinates. -/
theorem active_rotation_inverse (u v x y : ℝ) (hn : u^2+v^2 = 1) :
    u*(u*x+v*y)-v*(-v*x+u*y) = x ∧
    v*(u*x+v*y)+u*(-v*x+u*y) = y := by
  constructor
  · calc
      _ = (u^2+v^2)*x := by ring
      _ = _ := by rw [hn,one_mul]
  · calc
      _ = (u^2+v^2)*y := by ring
      _ = _ := by rw [hn,one_mul]

/-- For fixed first column of the active block, the two native clamp
diagonals are equivalent to fixing the complementary active diagonal. -/
theorem active_diag_iff (u v a c b b' : ℝ) (hv : v ≠ 0) :
    ((u^2*a-2*u*v*c+v^2*b = u^2*a-2*u*v*c+v^2*b') ∧
     (v^2*a+2*u*v*c+u^2*b = v^2*a+2*u*v*c+u^2*b')) ↔ b = b' := by
  constructor
  · intro h
    have e : v^2*b = v^2*b' := by linarith [h.1]
    exact (mul_left_cancel₀ (pow_ne_zero 2 hv)) e
  · rintro rfl
    exact ⟨rfl,rfl⟩

end Release
