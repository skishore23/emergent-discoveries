import SparseInverseSpec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace SparseInverse

def Step (a : ZMod 5) : Prop := a = 0 ∨ a = 1 ∨ a = -1

instance (a : ZMod 5) : Decidable (Step a) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def Near (a b : ZMod 5) : Prop := Step (b - a)

instance (a b : ZMod 5) : Decidable (Near a b) := inferInstanceAs (Decidable (Step (b - a)))

def Coarse {n : ℕ} (x y : Word n) : Prop := ∀ i, Near (x i) (y i)

def ScalarPreserves {n : ℕ} (g : Word n → ZMod 5) : Prop :=
  ∀ x y, Coarse x y → Near (g x) (g y)

theorem near_iff_distance (a b : ZMod 5) : Near a b ↔ cyclicDistance (b - a) ≤ 1 :=
  (show ∀ x y : ZMod 5, Near x y ↔ cyclicDistance (y - x) ≤ 1 by decide) a b

theorem coarse_iff_confusable {n : ℕ} (x y : Word n) :
    Coarse x y ↔ ¬ NativeDistinguishable x y := by
  simp only [Coarse, near_iff_distance, NativeDistinguishable, not_exists, not_le]
  exact forall_congr' (fun _ => by omega)

theorem near_refl (a : ZMod 5) : Near a a := by simp [Near, Step]

theorem near_succ (a : ZMod 5) : Near a (a + 1) := by simp [Near, Step]

theorem near_pred (a : ZMod 5) : Near a (a - 1) := by
  have h : a - 1 - a = -1 := by abel
  simp [Near, h, Step]

theorem near_symm (a b : ZMod 5) : Near a b → Near b a :=
  (show ∀ x y : ZMod 5, Near x y → Near y x by decide) a b

theorem near_cases (a b : ZMod 5) : Near a b → b = a ∨ b = a + 1 ∨ a = b + 1 :=
  (show ∀ x y : ZMod 5, Near x y → y = x ∨ y = x + 1 ∨ x = y + 1 by decide) a b

theorem near_midpoint (a b : ZMod 5) : ∃ z, Near a z ∧ Near z b :=
  (show ∀ x y : ZMod 5, ∃ z, Near x z ∧ Near z y by decide) a b

theorem triple_unique {a b : ZMod 5} (h₀ : Near a b)
    (h₁ : Near (a + 1) b) (h₂ : Near (a - 1) b) : b = a :=
  (show ∀ x y : ZMod 5, Near x y → Near (x+1) y → Near (x-1) y → y = x by decide)
    a b h₀ h₁ h₂

def increment (a b : ZMod 5) : ℤ :=
  if b - a = 1 then 1 else if b - a = -1 then -1 else 0

theorem increment_bounds (a b : ZMod 5) : -1 ≤ increment a b ∧ increment a b ≤ 1 := by
  unfold increment
  split
  · decide
  · split <;> decide

theorem increment_cast {a b : ZMod 5} (h : Near a b) :
    (increment a b : ZMod 5) = b - a :=
  (show ∀ x y : ZMod 5, Near x y → (increment x y : ZMod 5) = y - x by decide) a b h

theorem small_cast_inj {u v : ℤ}
    (hu : -2 ≤ u ∧ u ≤ 2) (hv : -2 ≤ v ∧ v ≤ 2)
    (h : (u : ZMod 5) = (v : ZMod 5)) : u = v := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u v 5).mp h
  change v - u = 5 * k at hk
  omega

theorem increment_reverse {a b : ZMod 5} (h : Near a b) :
    increment b a = -increment a b := by
  have h₀ := increment_bounds a b
  have h₁ := increment_bounds b a
  apply small_cast_inj (by omega) (by omega)
  rw [Int.cast_neg, increment_cast h, increment_cast (near_symm a b h)]
  abel

theorem increment_self (a : ZMod 5) : increment a a = 0 :=
  (show ∀ x : ZMod 5, increment x x = 0 by decide) a

theorem increment_square {a b c d : ZMod 5} (hab : Near a b) (hbd : Near b d)
    (hac : Near a c) (hcd : Near c d) :
    increment a b + increment b d = increment a c + increment c d := by
  have hb := increment_bounds a b
  have hd := increment_bounds b d
  have hc := increment_bounds a c
  have hd' := increment_bounds c d
  apply small_cast_inj (by omega) (by omega)
  simp only [Int.cast_add, increment_cast hab, increment_cast hbd,
    increment_cast hac, increment_cast hcd]
  abel

theorem increment_triangle {a b c : ZMod 5} (hab : Near a b) (hbc : Near b c)
    (hac : Near a c) : increment a b + increment b c = increment a c := by
  simpa only [increment_self, add_zero] using increment_square hab hbc hac (near_refl c)

theorem coarse_cons {n : ℕ} {a b : ZMod 5} {x y : Word n} (hab : Near a b)
    (hxy : Coarse x y) : Coarse (Fin.cons a x) (Fin.cons b y) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hab
  · simpa using hxy j

theorem coarse_refl {n : ℕ} (x : Word n) : Coarse x x := fun i => near_refl (x i)

theorem coarse_update {n : ℕ} {x y : Word n} (hxy : Coarse x y)
    (i : Fin n) {a b : ZMod 5} (hab : Near a b) :
    Coarse (Function.update x i a) (Function.update y i b) := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hab
  · simpa only [Function.update_of_ne hj] using hxy j

theorem coarse_midpoint {n : ℕ} (x y : Word n) : ∃ z, Coarse x z ∧ Coarse z y := by
  classical
  choose z hz using fun i : Fin n => near_midpoint (x i) (y i)
  exact ⟨z, fun i => (hz i).1, fun i => (hz i).2⟩

end SparseInverse
