import BundleSpec
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TopologyChallenge

private def count (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, u i

private theorem count_succ (u : ℕ → ℤ) (n : ℕ) :
    count u (n+1) = count u n + u n := by
  exact Finset.sum_range_succ u n

private theorem count_even (u : ℕ → ℤ) (h : PeriodDoublingRecurrence u) (n : ℕ) :
    count u (2*n) = (n : ℤ) - count u n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
      have heq : 2*(n+1) = (2*n+1)+1 := by omega
      rw [heq, count_succ, count_succ, ih, (h n).1, (h n).2, count_succ]
      push_cast
      ring

private theorem discrepancy_odd (u : ℕ → ℤ) (h : PeriodDoublingRecurrence u) (n : ℕ) :
    3 * count u (2*n+1) - ((2*n+1 : ℕ) : ℤ) =
      -(3 * count u n - (n : ℤ)) - 1 := by
  rw [count_succ, count_even u h n, (h n).1]
  push_cast
  ring

private def staircase : ℕ → ℕ
  | 0 => 0
  | n+1 => 4 * staircase n + 1

private theorem staircase_discrepancy (u : ℕ → ℤ) (h : PeriodDoublingRecurrence u)
    (n : ℕ) : 3 * count u (staircase n) - (staircase n : ℤ) = -(n : ℤ) := by
  induction n with
  | zero => simp [staircase, count]
  | succ n ih =>
      have heq : staircase (n+1) = 2*(2*staircase n)+1 := by
        simp [staircase]
        omega
      rw [heq, discrepancy_odd u h (2*staircase n), count_even u h (staircase n)]
      push_cast
      linarith

theorem period_doubling_winding_obstruction : BundleObstructionStatement := by
  intro u h rate
  rintro ⟨bound, hb⟩
  have hr (n : ℕ) :
      |(n : ℝ) + (count u n : ℝ) - rate * (n : ℝ)| ≤ bound := by
    simpa [winding, count] using hb n
  have hrate : 4 - 3 * rate = 0 := by
    by_contra hne
    have hp : 0 < |4 - 3 * rate| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * bound / |4 - 3 * rate|)
    have hlarge : 2 * bound < (n : ℝ) * |4 - 3 * rate| :=
      (div_lt_iff₀ hp).mp hn
    have hcount : (count u (2*n) : ℝ) = (n : ℝ) - (count u n : ℝ) := by
      exact_mod_cast count_even u h n
    have hsum :
        ((2*n : ℕ) : ℝ) + (count u (2*n) : ℝ) - rate * ((2*n : ℕ) : ℝ) +
          ((n : ℝ) + (count u n : ℝ) - rate * (n : ℝ)) =
            (n : ℝ) * (4 - 3 * rate) := by
      rw [hcount]
      push_cast
      ring
    have hsmall := (abs_add_le
      (((2*n : ℕ) : ℝ) + (count u (2*n) : ℝ) - rate * ((2*n : ℕ) : ℝ))
      ((n : ℝ) + (count u n : ℝ) - rate * (n : ℝ))).trans
        (add_le_add (hr (2*n)) (hr n))
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))] at hsmall
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * bound)
  have hd : 3 * (count u (staircase n) : ℝ) - (staircase n : ℝ) = -(n : ℝ) := by
    exact_mod_cast staircase_discrepancy u h n
  have hl := (abs_le.mp (hr (staircase n))).1
  have heq : rate = 4/3 := by linarith
  rw [heq] at hl
  linarith

#print axioms period_doubling_winding_obstruction

end TopologyChallenge
