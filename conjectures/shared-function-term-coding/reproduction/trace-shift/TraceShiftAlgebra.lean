import TraceShiftSpec
import Mathlib.Tactic

namespace TraceShiftRelay

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {c : K}

def slope (p : ℕ) (c x : K) := x ^ p - x + c

theorem slope_add (x t : K) :
    slope p c (x + t) = slope p c x + (t ^ p - t) := by
  simp only [slope, add_pow_char]
  ring

theorem slope_sub (x t : K) :
    slope p c (x - t) = slope p c x - (t ^ p - t) := by
  simp only [slope, sub_pow_char]
  ring

/-- A Frobenius-fixed ratio of two slopes must be one. A different ratio
would give an input whose slope is zero. -/
theorem slope_ratio_fixed (hn : ∀ x : K, slope p c x ≠ 0)
    {x z m : K} (hm : m ^ p = m) (hz : slope p c z = m * slope p c x) :
    m = 1 := by
  by_contra h
  have hd : m - 1 ≠ 0 := sub_ne_zero.mpr h
  have hp : (m - 1) ^ p = m - 1 := by rw [sub_pow_char, hm, one_pow]
  apply hn ((m * x - z) / (m - 1))
  rw [slope, div_pow, hp, sub_pow_char, mul_pow, hm, ← sub_div]
  field_simp [hd]
  unfold slope at hz
  linear_combination -hz

theorem shift_rigid (hn : ∀ x : K, slope p c x ≠ 0)
    {x w h m : K} (hd : slope p c x ≠ slope p c w)
    (hx : slope p c (x + h * slope p c x) = m * slope p c x)
    (hw : slope p c (w + h * slope p c w) = m * slope p c w) :
    h = 0 := by
  by_contra hh
  let a := slope p c x
  let b := slope p c w
  rw [slope_add, mul_pow] at hx hw
  change a + (h ^ p * a ^ p - h * a) = m * a at hx
  change b + (h ^ p * b ^ p - h * b) = m * b at hw
  have hcross : a ^ p * b - b ^ p * a = 0 := by
    apply (mul_eq_zero.mp (_ : h ^ p * (a ^ p * b - b ^ p * a) = 0)).resolve_left
      (pow_ne_zero _ hh)
    linear_combination b * hx - a * hw
  have hab : (b / a) ^ p = b / a := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ (hn x)) (hn x)]
    linear_combination -hcross
  have hba : b = (b / a) * a := by rw [div_mul_cancel₀ _ (hn x)]
  have hone := slope_ratio_fixed hn hab hba
  rw [hone, one_mul] at hba
  exact hd hba.symm

end TraceShiftRelay
