import OneCoordinateSpec
import Mathlib.Tactic.Linarith

example : ∀ x y : Fin 5,
    (x - y = 2 ∨ x - y = 3) ↔ ((x.val + 2) % 5 = y.val ∨ (y.val + 2) % 5 = x.val) := by
  decide

example (d : ℝ) : (2 : ℝ) / 5 < min d (1 - d) ↔ (2 : ℝ) / 5 < d ∧ d < (3 : ℝ) / 5 := by
  rw [lt_min_iff]
  constructor
  · intro ⟨h, h'⟩
    exact ⟨h, by linarith⟩
  · intro ⟨h, h'⟩
    exact ⟨h, by linarith⟩
