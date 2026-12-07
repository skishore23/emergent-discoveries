module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ReplaySpec

namespace IntegerBalance

open scoped BigOperators

def excess (k q : ℕ) : ℝ :=
  ((k : ℝ) - q) * ((k : ℝ) - q - 1)

/-- The affine line through the square values at q and q+1 supports the integer square cost. -/
theorem excess_nonnegative (k q : ℕ) : 0 ≤ excess k q := by
  unfold excess
  by_cases h : k ≤ q
  · have h' : (k : ℝ) ≤ q := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (by linarith)
  · have h' : q+1 ≤ k := by omega
    have h'' : (q : ℝ)+1 ≤ k := by exact_mod_cast h'
    exact mul_nonneg (by linarith) (by linarith)

theorem extra_paid (k q : ℕ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    2 * ((q : ℝ) - k) * t ≤ excess k q := by
  by_cases h : q ≤ k
  · have hre : (q : ℝ) ≤ k := by exact_mod_cast h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) lo).trans (excess_nonnegative k q)
  · have h' : k+1 ≤ q := by omega
    have hre : (k : ℝ)+1 ≤ q := by exact_mod_cast h'
    have fact : excess k q - 2*((q : ℝ)-k)*t =
        ((q : ℝ)-k)*((q : ℝ)-k+1-2*t) := by unfold excess; ring
    apply sub_nonneg.mp
    rw [fact]
    exact mul_nonneg (by linarith) (by linarith)

theorem balance_sum {S : Type*} [Fintype S] (marked : S) (count : S → ℕ)
    (q r : ℕ) (hr : r ≤ Fintype.card S)
    (total : ∑ s, count s = Fintype.card S * q + r)
    (root : ℝ) (lo : 0 ≤ root) (hi : root ≤ 1) :
    ((Fintype.card S-r : ℕ) : ℝ)*(q : ℝ)^2 + (r : ℝ)*((q : ℝ)+1)^2
        + 2*(q : ℝ)*root + root^2 ≤
      (∑ s, ((count s : ℝ))^2) + 2*(count marked : ℝ)*root + root^2 := by
  have first := extra_paid (count marked) q root lo hi
  have sum_ge : excess (count marked) q ≤ ∑ s, excess (count s) q :=
    Finset.single_le_sum (fun i _ => excess_nonnegative (count i) q)
      (Finset.mem_univ marked)
  have all_le := first.trans sum_ge
  have identity :
      (∑ s, excess (count s) q) =
      (∑ s, ((count s : ℝ))^2) -
        ((2*(q : ℝ)+1)*∑ s, (count s : ℝ)) +
        (Fintype.card S : ℝ)*((q : ℝ)*((q : ℝ)+1)) := by
    simp_rw [show ∀ k, excess k q =
        (k : ℝ)^2 - (2*(q : ℝ)+1)*(k : ℝ) + (q : ℝ)*((q : ℝ)+1) from
      fun k => by unfold excess; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have tc : (∑ s, (count s : ℝ)) =
      (Fintype.card S : ℝ)*(q : ℝ)+(r : ℝ) := by exact_mod_cast total
  rw [identity, tc] at all_le
  rw [Nat.cast_sub hr]
  linarith only [all_le]


end IntegerBalance

end ReplaySpec
