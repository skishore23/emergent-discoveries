import QuadraticInverseSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuadraticInverse

open Real

theorem integer_exponent_of_rate {p : ℕ} (hp : 1 < p)
    (valid : ℕ → ℕ → ℕ → Prop)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcard : ∀ n m s, valid n m s → s ≤ p ^ n)
    (hgap : ∀ n m s, 0 < n → m ≤ n → valid n m s → s < p ^ n)
    (hrate : ∀ n m s, 0 < n → 0 < s → m ≤ 2 * n → valid n m s →
      a * (n : ℝ) ≤ b * ((n : ℝ) * log p - log s) +
        c * max 0 ((m : ℝ) - n) + d) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n m s, L * m ≤ (L + 1) * n →
      valid n m s → s ^ L * 2 ^ n ≤ p ^ (L * n) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hpP : (0 : ℝ) < p := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (4 * d / a))
  have hNd : 4 * d < (N : ℝ) * a :=
    (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hN)
  obtain ⟨L, hL⟩ := exists_nat_gt
    (max (N : ℝ) (max (4 * (b * log 2 + c) / a) ((N : ℝ) * log 2 * (p : ℝ)^N)))
  have hNL : N < L := by
    exact_mod_cast (le_max_left _ _).trans_lt hL
  have hN₁ : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hL₀ : 0 < L := by omega
  have hL₁ : 1 ≤ L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL₀
  have hLR₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL₁
  have hscaleL : 4 * (b * log 2 + c) / a < (L : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hscale : 4 * (b * log 2 + c) < (L : ℝ) * a := (div_lt_iff₀ ha).mp hscaleL
  have hsmall : (N : ℝ) * log 2 * (p : ℝ)^N < L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  refine ⟨L, hL₁, ?_⟩
  intro n m s hwidth hvalid
  by_cases hn : n = 0
  · subst n
    have hcard' : s ≤ 1 := by simpa using hcard 0 m s hvalid
    simpa using Nat.pow_le_pow_left hcard' L
  by_cases hs : s = 0
  · simp [hs, zero_pow hL₀.ne']
  have hnN : 0 < n := Nat.pos_of_ne_zero hn
  have hsN : 0 < s := Nat.pos_of_ne_zero hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnN
  have hsR : (0 : ℝ) < s := by exact_mod_cast hsN
  have hwidthR : (L : ℝ) * m ≤ ((L : ℝ) + 1) * n := by exact_mod_cast hwidth
  have hwidthE : (m : ℝ) - n ≤ n / (L : ℝ) := by
    apply (le_div_iff₀ hLR).mpr
    nlinarith only [hwidthR]
  let F : ℝ := (n : ℝ) * log p - log s
  by_contra! hfail
  have hfR : (p : ℝ) ^ (L * n) < (s : ℝ)^L * 2^n := by exact_mod_cast hfail
  have hf := log_lt_log (by positivity : 0 < (p : ℝ)^(L*n)) hfR
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, Nat.cast_mul] at hf
  have hf' : F < (n : ℝ) * log 2 / L := by
    apply (lt_div_iff₀ hLR).mpr
    dsimp [F]
    nlinarith only [hf]
  by_cases hsmallN : n < N
  · have hnm : m ≤ n := by
      by_contra! hnml
      have hh := (Nat.mul_le_mul_left L (show n + 1 ≤ m by omega)).trans hwidth
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hh
      omega
    have hgapN : s + 1 ≤ p^n := by have := hgap n m s hnN hnm hvalid; omega
    have hgapR : (s : ℝ) + 1 ≤ (p : ℝ)^n := by exact_mod_cast hgapN
    have haN : 0 < (p : ℝ)^n := by positivity
    have hsRatio := log_le_sub_one_of_pos (div_pos hsR haN)
    rw [log_div hsR.ne' haN.ne', log_pow] at hsRatio
    have hh : (1 : ℝ) / (p : ℝ)^n ≤ 1 - (s : ℝ) / (p : ℝ)^n := by
      rw [sub_div' (by positivity : (p : ℝ)^n ≠ 0)]
      exact div_le_div_of_nonneg_right (by linarith) haN.le
    have hinv : (1 : ℝ) / (p : ℝ)^N ≤ 1 / (p : ℝ)^n :=
      one_div_le_one_div_of_le haN (pow_le_pow_right₀ hpR.le hsmallN.le)
    have hNnR : (n : ℝ) ≤ N := by exact_mod_cast hsmallN.le
    have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hS : (N : ℝ) * log 2 / L < 1 / (p : ℝ)^N := by
      rw [div_lt_div_iff₀ hLR (by positivity : (0 : ℝ) < (p : ℝ)^N)]
      simpa using hsmall
    have hT : (n : ℝ) * log 2 / L ≤ (N : ℝ) * log 2 / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNnR hlog2.le) hLR.le
    dsimp [F] at hf'
    linarith only [hsRatio, hh, hinv, hS, hT, hf']
  · have hNnR : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    have hdiv : (n : ℝ) / L ≤ n := by
      simpa using div_le_div_of_nonneg_left hnR.le (by norm_num : (0 : ℝ) < 1) hLR₁
    have hmR : (m : ℝ) ≤ 2 * n := by linarith
    have hm : m ≤ 2 * n := by exact_mod_cast hmR
    have hmarg : max 0 ((m : ℝ) - n) ≤ n / L :=
      max_le (by positivity) hwidthE
    have hh := hrate n m s hnN hsN hm hvalid
    change a * (n : ℝ) ≤ b * F + c * max 0 ((m : ℝ) - n) + d at hh
    have hd' : d < (a * (n : ℝ)) / 4 := by
      have h := mul_le_mul_of_nonneg_right hNnR ha.le
      nlinarith only [hNd, h]
    have hscale' : (b * log 2 + c) / L < a / 4 := by
      apply (div_lt_iff₀ hLR).mpr
      nlinarith only [hscale]
    have hmul : ((n : ℝ) / L) * (b * log 2 + c) < a * (n : ℝ) / 4 := by
      calc
        _ = (n : ℝ) * ((b * log 2 + c) / L) := by ring
        _ < (n : ℝ) * (a / 4) := mul_lt_mul_of_pos_left hscale' hnR
        _ = _ := by ring
    have hfb := mul_le_mul_of_nonneg_left hf'.le hb
    have hmc := mul_le_mul_of_nonneg_left hmarg hc
    have heq : b * ((n : ℝ) * log 2 / L) + c * (n / L) =
        ((n : ℝ) / L) * (b * log 2 + c) := by ring
    have hprod : 0 < a * (n : ℝ) := mul_pos ha hnR
    linarith only [hh, hd', hmul, hfb, hmc, heq, hprod]

end QuadraticInverse
