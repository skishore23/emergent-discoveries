import PrimeAffineSpec
import Mathlib.Tactic

namespace PrimeAffine

private theorem orderedBins {p q : ℕ} [NeZero p] {a b : ZMod p} (hab : a.val ≤ b.val)
    {s t : ℝ} (hs : 0 ≤ s ∧ s < 1 / (p : ℝ)) (ht : 0 ≤ t ∧ t < 1 / (p : ℝ))
    (hq : 1 ≤ q)
    (h : (q : ℝ) / p < |(a.val : ℝ) / p + s - ((b.val : ℝ) / p + t)| ∧
      |(a.val : ℝ) / p + s - ((b.val : ℝ) / p + t)| < 1 - (q : ℝ) / p) :
    q ≤ (b - a).val ∧ (b - a).val ≤ p - q ∧
      ((b - a).val = q → s < t) ∧ ((b - a).val = p - q → t < s) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (NeZero.pos p)
  have hs₁ := (lt_div_iff₀ hp).mp hs.2
  have ht₁ := (lt_div_iff₀ hp).mp ht.2
  have hs₀ := mul_nonneg hs.1 hp.le
  have ht₀ := mul_nonneg ht.1 hp.le
  let d := b.val - a.val
  have hd : (d : ℝ) = (b.val : ℝ) - a.val := Nat.cast_sub hab
  have hd₀ : (0 : ℝ) ≤ d := by positivity
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he : ((b.val : ℝ) / p + t - ((a.val : ℝ) / p + s)) * p =
      (d : ℝ) + t * p - s * p := by
    rw [hd]
    field_simp
    ring
  have he' : |(a.val : ℝ) / p + s - ((b.val : ℝ) / p + t)| * p =
      |(d : ℝ) + t * p - s * p| := by
    rw [abs_sub_comm, ← he, abs_mul, abs_of_pos hp]
  have hlo := (div_lt_iff₀ hp).mp h.1
  have hup := mul_lt_mul_of_pos_right h.2 hp
  have hpq : (1 - (q : ℝ) / p) * p = (p : ℝ) - q := by field_simp
  rw [he'] at hlo hup
  rw [hpq] at hup
  have hf : (q : ℝ) < (d : ℝ) + t * p - s * p := by
    by_contra! hn
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, hn⟩)) hlo
  have hu := (abs_lt.mp hup).2
  rw [ZMod.val_sub hab]
  change q ≤ d ∧ d ≤ p - q ∧ (d = q → s < t) ∧ (d = p - q → t < s)
  have hqle : q ≤ p := by
    have : (q : ℝ) ≤ p := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hn
    have : (d : ℝ) + 1 ≤ q := by exact_mod_cast hn
    linarith
  · by_contra! hn
    have : (p : ℝ) + 1 ≤ (d : ℝ) + q := by exact_mod_cast (show p + 1 ≤ d + q by omega)
    linarith
  · intro hh
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [hh] at hf
    linarith
  · intro hh
    rw [hh, Nat.cast_sub hqle] at hu
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith

theorem separatedBins {p q : ℕ} [NeZero p] {a b : ZMod p} {s t : ℝ}
    (hs : 0 ≤ s ∧ s < 1 / (p : ℝ)) (ht : 0 ≤ t ∧ t < 1 / (p : ℝ))
    (hq : 1 ≤ q)
    (h : (q : ℝ) / p < |(a.val : ℝ) / p + s - ((b.val : ℝ) / p + t)| ∧
      |(a.val : ℝ) / p + s - ((b.val : ℝ) / p + t)| < 1 - (q : ℝ) / p) :
    q ≤ cyclicDistance (b - a) ∧
      ((b - a).val = q → s < t) ∧ ((b - a).val = p - q → t < s) := by
  have finish {d : ℕ} (hl : q ≤ d) (hu : d ≤ p - q) : q ≤ min d (p - d) :=
    le_min hl (by omega)
  rcases le_total a.val b.val with hab | hba
  · obtain ⟨hl, hu, h₁, h₂⟩ := orderedBins hab hs ht hq h
    exact ⟨finish hl hu, h₁, h₂⟩
  · rw [abs_sub_comm] at h
    obtain ⟨hl, hu, h₁, h₂⟩ := orderedBins hba ht hs hq h
    have hn : a - b ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at hl
      omega
    have hv : (b - a).val = p - (a - b).val := by
      let _ : NeZero (a - b) := ⟨hn⟩
      rw [← neg_sub, ZMod.val_neg_of_ne_zero]
    refine ⟨finish ?_ ?_, ?_, ?_⟩
    · rw [hv]
      omega
    · rw [hv]
      omega
    · intro he
      apply h₂
      omega
    · intro he
      apply h₁
      omega

end PrimeAffine
