import SparseInverseScalarGeometry

open scoped BigOperators

namespace SparseInverse

def SignedProjection {n : ℕ} (g : Word n → ZMod 5) : Prop :=
  ∃ (i : Fin n) (c : ZMod 5) (e : ℤ), (e = 1 ∨ e = -1) ∧
    ∀ x, g x = c + (e : ZMod 5) * x i

private theorem signed_triple {a b : ZMod 5} {e : ℤ} (he : e = 1 ∨ e = -1)
    (h₀ : Near a b) (h₁ : Near (a + (e : ZMod 5)) b)
    (h₂ : Near (a - (e : ZMod 5)) b) : b = a := by
  rcases he with rfl | rfl
  · exact triple_unique h₀ (by simpa using h₁) (by simpa using h₂)
  · exact triple_unique h₀ (by simpa using h₂) (by simpa [sub_eq_add_neg] using h₁)

theorem projection_of_line {n : ℕ} {g : Word n → ZMod 5} (hg : ScalarPreserves g)
    (i : Fin n) (x : Word n) (c : ZMod 5) (e : ℤ) (he : e = 1 ∨ e = -1)
    (hx : ∀ a, g (Function.update x i a) = c + (e : ZMod 5) * a) :
    SignedProjection g := by
  have transfer (u v : Word n) (huv : Coarse u v)
      (hu : ∀ a, g (Function.update u i a) = c + (e : ZMod 5) * a) :
      ∀ a, g (Function.update v i a) = c + (e : ZMod 5) * a := by
    intro a
    have h₀ := hg _ _ (coarse_update huv i (near_refl a))
    have h₁ := hg _ _ (coarse_update huv i (near_symm _ _ (near_succ a)))
    have h₂ := hg _ _ (coarse_update huv i (near_symm _ _ (near_pred a)))
    rw [hu] at h₀ h₁ h₂
    rw [mul_add, mul_one, ← add_assoc] at h₁
    rw [mul_sub, mul_one, ← add_sub_assoc] at h₂
    exact signed_triple he h₀ h₁ h₂
  refine ⟨i, c, e, he, fun y => ?_⟩
  obtain ⟨v, hxv, hvy⟩ := coarse_midpoint x y
  have hy := transfer v y hvy (transfer x v hxv hx) (y i)
  simpa only [Function.update_eq_self] using hy

def headIncrement {n : ℕ} (g : Word (n+1) → ZMod 5) (x : Word n) (t : ℕ) : ℤ :=
  increment (g (Fin.cons (t : ZMod 5) x)) (g (Fin.cons ((t+1 : ℕ) : ZMod 5) x))

def headPrefix {n : ℕ} (g : Word (n+1) → ZMod 5) (x : Word n) (t : ℕ) : ℤ :=
  ∑ k ∈ Finset.range t, headIncrement g x k

theorem headPrefix_succ {n : ℕ} (g : Word (n+1) → ZMod 5) (x : Word n) (t : ℕ) :
    headPrefix g x (t+1) = headPrefix g x t + headIncrement g x t :=
  Finset.sum_range_succ _ _

theorem headPrefix_cast {n : ℕ} {g : Word (n+1) → ZMod 5}
    (hg : ScalarPreserves g) (x : Word n) (t : ℕ) :
    (headPrefix g x t : ZMod 5) = g (Fin.cons (t : ZMod 5) x) - g (Fin.cons 0 x) := by
  induction t with
  | zero => simp [headPrefix]
  | succ t ih =>
    rw [headPrefix_succ, Int.cast_add, ih, headIncrement, increment_cast]
    · abel
    · apply hg
      apply coarse_cons _ (coarse_refl x)
      simpa only [Nat.cast_succ] using near_succ (t : ZMod 5)

theorem projection_of_head_winding {n : ℕ} {g : Word (n+1) → ZMod 5}
    (hg : ScalarPreserves g) (x : Word n) (hx : headPrefix g x 5 ≠ 0) :
    SignedProjection g := by
  have hcast : (headPrefix g x 5 : ZMod 5) = 0 := by
    rw [headPrefix_cast hg x 5]
    change g (Fin.cons (5 : ZMod 5) x) - g (Fin.cons 0 x) = 0
    rw [show (5 : ZMod 5) = 0 by decide, sub_self]
  obtain ⟨e, heq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hcast
  change headPrefix g x 5 = 5 * e at heq
  have bound (t : ℕ) : -1 ≤ headIncrement g x t ∧ headIncrement g x t ≤ 1 :=
    increment_bounds _ _
  have hsum : headPrefix g x 5 =
      headIncrement g x 0 + headIncrement g x 1 + headIncrement g x 2 +
        headIncrement g x 3 + headIncrement g x 4 := by
    simp [headPrefix, Finset.sum_range_succ]
  have h₀ := bound 0
  have h₁ := bound 1
  have h₂ := bound 2
  have h₃ := bound 3
  have h₄ := bound 4
  have he : e = 1 ∨ e = -1 := by omega
  have each (t : ℕ) (ht : t < 5) : headIncrement g x t = e := by
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht' with rfl | rfl | rfl | rfl | rfl <;> omega
  have hprefix (t : ℕ) (ht : t ≤ 5) : headPrefix g x t = e * t := by
    induction t with
    | zero => simp [headPrefix]
    | succ t ih =>
      rw [headPrefix_succ, ih (by omega), each t (by omega), Nat.cast_succ, mul_add, mul_one]
  refine projection_of_line hg 0 (Fin.cons 0 x) (g (Fin.cons 0 x)) e he (fun a => ?_)
  rw [Fin.update_cons_zero]
  have hh := headPrefix_cast hg x a.val
  rw [hprefix a.val (Nat.le_of_lt (ZMod.val_lt a)), Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val] at hh
  rw [hh]
  abel

theorem headPrefix_vertical {n : ℕ} {g : Word (n+1) → ZMod 5}
    (hg : ScalarPreserves g) {x y : Word n} (hxy : Coarse x y) (t : ℕ) :
    headPrefix g x t + increment (g (Fin.cons (t : ZMod 5) x)) (g (Fin.cons (t : ZMod 5) y)) =
      increment (g (Fin.cons 0 x)) (g (Fin.cons 0 y)) + headPrefix g y t := by
  induction t with
  | zero => simp [headPrefix]
  | succ t ih =>
    have hs : Near (t : ZMod 5) ((t+1 : ℕ) : ZMod 5) := by
      simpa only [Nat.cast_succ] using near_succ (t : ZMod 5)
    have hsquare := increment_square
      (hg _ _ (coarse_cons hs (coarse_refl x)))
      (hg _ _ (coarse_cons (near_refl _) hxy))
      (hg _ _ (coarse_cons (near_refl _) hxy))
      (hg _ _ (coarse_cons hs (coarse_refl y)))
    rw [headPrefix_succ, headPrefix_succ, headIncrement, headIncrement]
    omega

theorem headPrefix_horizontal {n : ℕ} {g : Word (n+1) → ZMod 5}
    (hz : ∀ x, headPrefix g x 5 = 0) (x : Word n) (a b : ZMod 5) (hab : Near a b)
    (hg : ScalarPreserves g) :
    headPrefix g x b.val - headPrefix g x a.val =
      increment (g (Fin.cons a x)) (g (Fin.cons b x)) := by
  have hs (a : ZMod 5) : headPrefix g x (a+1).val - headPrefix g x a.val =
      increment (g (Fin.cons a x)) (g (Fin.cons (a+1) x)) := by
    have ha : (a+1).val = if a.val = 4 then 0 else a.val+1 :=
      (show ∀ z : ZMod 5, (z+1).val = if z.val = 4 then 0 else z.val+1 by decide) a
    have he := headPrefix_succ g x a.val
    have hi : headIncrement g x a.val =
        increment (g (Fin.cons a x)) (g (Fin.cons (a+1) x)) := by
      simp [headIncrement, Nat.cast_succ]
    rw [hi] at he
    by_cases h : a.val = 4
    · rw [ha, ite_eq_left h, show headPrefix g x 0 = 0 by simp [headPrefix]]
      rw [h, show 4+1 = 5 by decide, hz] at he
      rw [h]
      omega
    · rw [ha, ite_eq_right h, he, add_sub_cancel_left]
  rcases near_cases a b hab with h | h | h
  · subst b
    rw [sub_self, increment_self]
  · subst b
    exact hs a
  · have h' := hs b
    rw [← h] at h'
    have hi := increment_reverse (hg _ _ (coarse_cons hab (coarse_refl x)))
    omega

end SparseInverse
