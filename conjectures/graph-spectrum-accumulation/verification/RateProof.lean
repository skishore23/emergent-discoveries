import RateSpec
import PowerProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SpectralAccumulation

private theorem enough_trials (V S N : ℕ) (hV : 0 < V) (hS : 0 < S) (hle : S ≤ V)
    (above : (V : ℝ) / S * Real.log V < N) :
    V * (V - S) ^ N < V ^ N := by
  have hv : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  have hs : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let p : ℝ := (S : ℝ) / V
  have pPos : 0 < p := div_pos hs hv
  have pLe : p ≤ 1 := (div_le_one hv).mpr (Nat.cast_le.mpr hle)
  have enough : Real.log V < (N : ℝ) * p := by
    calc
      Real.log V = ((V : ℝ) / S * Real.log V) * p := by unfold p; field_simp
      _ < (N : ℝ) * p := mul_lt_mul_of_pos_right above pPos
  have exponential : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have bound : (V : ℝ) * (1 - p) ^ N < 1 := by
    calc
      (V : ℝ) * (1 - p) ^ N ≤ V * Real.exp (-p) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr pLe) exponential N) hv.le
      _ = V * Real.exp (-(N : ℝ) * p) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      _ < V * Real.exp (-Real.log V) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hv
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hv, mul_inv_cancel₀ hv.ne']
  have rewrite : ((V - S : ℕ) : ℝ) = (1 - p) * V := by
    rw [Nat.cast_sub hle]
    unfold p
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hv.ne']
  have cast : (↑(V * (V - S) ^ N) : ℝ) < (↑(V ^ N) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, rewrite, mul_pow, ← mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right bound (pow_pos hv N)
  exact_mod_cast cast

theorem arithmeticalCover : trialStatement := by
  intro V G a b r n hr hab
  apply countedPowerGluing V G a b r n (trialCount r n) hab
  apply enough_trials
  · exact pow_pos (Nat.succ_pos r) n
  · exact pow_pos hr n
  · exact Nat.pow_le_pow_left (Nat.le_succ r) n
  · unfold trialCount
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_of_pos_right _ zero_lt_one)

end SpectralAccumulation

#print axioms SpectralAccumulation.arithmeticalCover
