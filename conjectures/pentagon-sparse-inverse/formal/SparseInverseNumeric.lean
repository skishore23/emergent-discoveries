import SparseInverseSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace SparseInverse

open Real

private theorem log_five_upper : log 5 ≤ 9/4 := by
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₅ := log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
  have he : log 5 = log (5/4) + 2 * log 2 := by
    rw [show (5:ℝ) = (5/4)*2^2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  rw [he]
  linarith

private theorem log_ratio_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1-b/a ≤ log a - log b := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  linarith

/-- Numerical conclusion from the size bounds on the slice, bad rules and matches.
The retained width is `m - h`. The match exponent adds the unmatched source
width and unmatched retained width. -/
theorem numeric_bound
    (K n m D D' h r g k s : ℕ)
    (hK : 1 ≤ K) (hn : 0 < n) (hD : 0 < D) (_hD' : D' ≤ 5^n)
    (hhm : h ≤ m) (hhubs : h*100*(K+1) ≤ K*n)
    (hretain : D ≤ 5^h * D') (hwidth : L K * m ≤ (L K + 1) * n)
    (hgreedy : g ≤ K*100*(K+1)*r)
    (hcount : D'*(10^K)^r ≤ 5^(m-h)*(10^K-1)^r)
    (hks : k ≤ s) (hkm : k ≤ m-h) (hsg : s+g ≤ n)
    (himage : D' ≤ 5^(k+g)*3^(n-s-g))
    (hmatch : D'*2^(m-h-k) ≤ 5^(n-k+(m-h-k))*4^k) :
    D ^ L K * 2^n ≤ 5^(L K*n) := by
  let ell : ℝ := L K
  let A : ℝ := (n:ℝ)*log 5 - log D'
  let B : ℝ := ((m-h : ℕ):ℝ)*log 5 - log D'
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have hDD : (0:ℝ) < D := by exact_mod_cast hD
  have hD'p : 0 < D' := by
    by_contra! hz
    have he : D' = 0 := by omega
    simp [he] at hretain
    omega
  have hDD' : (0:ℝ) < D' := by exact_mod_cast hD'p
  have hpow : (10:ℝ)^K ≥ 10 := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hK)
  have hellEq : ell = 1000000*((K:ℝ)+1)^2*10^K := by
    simp [ell, L]
  have hEll : 1000 ≤ ell := by
    rw [hellEq]
    have h₁ : (1:ℝ) ≤ ((K:ℝ)+1)^2 := by
      simpa using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
        (show (1:ℝ) ≤ K+1 by linarith [show (0:ℝ) ≤ K by positivity]) 2)
    have hh := mul_le_mul h₁ hpow (by norm_num) (by positivity)
    linarith only [hh]
  have hellp : 0 < ell := by linarith
  have hlog5p : 0 < log 5 := log_pos (by norm_num)
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hwidthR : (m:ℝ) - n ≤ n/ell := by
    apply (le_div_iff₀ hellp).mpr
    have hh : ell * m ≤ (ell+1)*n := by
      dsimp [ell]
      exact_mod_cast hwidth
    nlinarith only [hh]
  have hhubR : (h:ℝ) ≤ n/100 := by
    have hh : (h:ℝ)*100*((K:ℝ)+1) ≤ K*n := by exact_mod_cast hhubs
    have hKn : (0:ℝ) ≤ K := by positivity
    have hhn : (0:ℝ) ≤ h := by positivity
    have hmain : (K:ℝ)*(100*h-n) ≤ 0 := by nlinarith only [hh, hhn]
    have hKp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hle := nonpos_of_mul_nonpos_right hmain hKp
    linarith
  by_contra! hfail
  have hfailR : (5:ℝ)^(L K*n) < (D:ℝ)^L K * 2^n := by exact_mod_cast hfail
  have hf := log_lt_log (by positivity : (0:ℝ) < 5^(L K*n)) hfailR
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, Nat.cast_mul] at hf
  have hf' : (n:ℝ)*log 5 - log D < (n:ℝ)/ell := by
    apply (lt_div_iff₀ hellp).mpr
    change ell * n * log 5 < ell * log D + n * log 2 at hf
    nlinarith only [hf, mul_le_mul_of_nonneg_left hlog2 hnn.le]
  have hretR : (D:ℝ) ≤ 5^h * D' := by exact_mod_cast hretain
  have hret := log_le_log hDD hretR
  rw [log_mul (by positivity) hDD'.ne', log_pow] at hret
  have hA : A ≤ (n:ℝ)/40 := by
    have h1 := mul_le_mul hhubR log_five_upper hlog5p.le (by positivity)
    have h2 : (n:ℝ)/ell ≤ n/1000 := by
      exact div_le_div_of_nonneg_left hnn.le (by norm_num) hEll
    dsimp [A]
    linarith
  have hB : B ≤ 4*(n:ℝ)/ell := by
    have hm : ((m-h:ℕ):ℝ) = (m:ℝ)-h := Nat.cast_sub hhm
    have hw := mul_le_mul_of_nonneg_right hwidthR hlog5p.le
    have hq := mul_le_mul_of_nonneg_left log_five_upper (show 0 ≤ (n:ℝ)/ell by positivity)
    dsimp [B]
    rw [hm]
    have hq0 : (0:ℝ) ≤ n/ell := by positivity
    rw [mul_div_assoc]
    nlinarith only [hw, hq, hf', hret, hq0]
  have ht : (0:ℝ) < (10:ℝ)^K - 1 := by linarith
  have hcountR : (D':ℝ)*((10:ℝ)^K)^r ≤ 5^(m-h)*((10:ℝ)^K-1)^r := by
    have htNat : 1 ≤ (10:ℕ)^K := Nat.one_le_pow K 10 (by decide)
    have hc : ((D'*(10^K)^r:ℕ):ℝ) ≤ ((5^(m-h)*(10^K-1)^r:ℕ):ℝ) :=
      Nat.cast_le.mpr hcount
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub htNat, Nat.cast_one,
      Nat.cast_ofNat] using hc
  have hrc := log_le_log (by positivity : 0 < (D':ℝ)*((10:ℝ)^K)^r) hcountR
  rw [log_mul hDD'.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_pow ((10:ℝ)^K) r, log_pow (5:ℝ) (m-h), log_pow ((10:ℝ)^K-1) r] at hrc
  have hdec : log ((10:ℝ)^K-1) - log ((10:ℝ)^K) ≤ -1/10^K := by
    have hh := log_le_sub_one_of_pos (div_pos ht (by positivity : 0 < (10:ℝ)^K))
    rw [log_div ht.ne' (by positivity), sub_div, div_self (by positivity : (10:ℝ)^K ≠ 0)] at hh
    simpa only [sub_sub_cancel_left, neg_div] using hh
  have hrB : (r:ℝ) ≤ B * 10^K := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<10^K)).mp
    dsimp [B]
    have hh := mul_le_mul_of_nonneg_left hdec (show (0:ℝ) ≤ r by positivity)
    rw [neg_div, mul_neg, mul_one_div] at hh
    linarith only [hrc, hh]
  have hgR : (g:ℝ) ≤ (K:ℝ)*100*((K:ℝ)+1)*r := by exact_mod_cast hgreedy
  have hgBound : (g:ℝ) ≤ n/1000 := by
    have hr' := hrB.trans (mul_le_mul_of_nonneg_right hB (show (0:ℝ) ≤ 10^K by positivity))
    have hh := hgR.trans (mul_le_mul_of_nonneg_left hr' (show (0:ℝ) ≤ (K:ℝ)*100*((K:ℝ)+1) by positivity))
    apply (le_of_mul_le_mul_right _ hellp)
    calc
      (g:ℝ)*ell ≤ ((K:ℝ)*100*((K:ℝ)+1)*(4*n/ell*10^K))*ell :=
        mul_le_mul_of_nonneg_right hh hellp.le
      _ = 400*(K:ℝ)*((K:ℝ)+1)*n*10^K := by field_simp; ring
      _ ≤ (n/1000)*ell := by
        rw [hellEq]
        have hcoef : (400:ℝ)*K*(K+1) ≤ 1000*(K+1)^2 := by nlinarith only [show (0:ℝ) ≤ K by positivity, sq_nonneg (K:ℝ)]
        convert mul_le_mul_of_nonneg_right hcoef (show (0:ℝ) ≤ n*10^K by positivity) using 1 <;> ring
  have hksR : (k:ℝ) ≤ s := by exact_mod_cast hks
  have hsgR : (s:ℝ)+g ≤ n := by exact_mod_cast hsg
  have hsub1 : ((n-s-g:ℕ):ℝ) = (n:ℝ)-s-g := by
    rw [Nat.cast_sub (by omega : g ≤ n-s), Nat.cast_sub (by omega : s ≤ n)]
  have himageR : (D':ℝ) ≤ 5^(k+g)*3^(n-s-g) := by exact_mod_cast himage
  have hi := log_le_log hDD' himageR
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_add, hsub1] at hi
  have h53 : (2:ℝ)/5 ≤ log 5 - log 3 := by
    have := log_ratio_lower (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 3)
    linarith
  have hkc : (9:ℝ)*n/10 ≤ k := by
    dsimp [A] at hA
    have h5 : (2:ℝ)/5 ≤ log 5 := by
      linarith [log_pos (show (1:ℝ) < 3 by norm_num)]
    have h₁ := mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hksR)
    have h₂ := mul_le_mul_of_nonneg_left h53 (show 0 ≤ (n:ℝ)-s-g by linarith)
    nlinarith only [hA, hi, h₁, h₂, hgBound, hnn]
  have hkn : k ≤ n := by omega
  have hsub2 : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub hkn
  have hsub3 : ((m-h-k:ℕ):ℝ) = (m:ℝ)-h-k := by
    rw [Nat.cast_sub hkm, Nat.cast_sub hhm]
  have hmatchR : (D':ℝ)*2^(m-h-k) ≤ 5^(n-k+(m-h-k))*4^k := by exact_mod_cast hmatch
  have hm := log_le_log (by positivity : 0 < (D':ℝ)*2^(m-h-k)) hmatchR
  rw [log_mul hDD'.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_add, hsub2, hsub3] at hm
  have h54 : (1:ℝ)/5 ≤ log 5 - log 4 := by
    have := log_ratio_lower (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 4)
    linarith
  have h52 : log 5 - log 2 ≤ 3/2 := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 5/2 by norm_num)
    rw [log_div (by norm_num) (by norm_num)] at hh
    linarith
  have hmk : 0 ≤ (m:ℝ)-h-k := by rw [← hsub3]; positivity
  have hmk' : (m:ℝ)-h-k ≤ n/10+n/ell := by
    have hh : (0:ℝ) ≤ h := by positivity
    linarith
  have hz := mul_le_mul_of_nonneg_left h54 (show (0:ℝ) ≤ k by positivity)
  have hy := mul_le_mul_of_nonneg_left h52 hmk
  have hw := mul_le_mul_of_nonneg_right hmk' (show (0:ℝ) ≤ 3/2 by norm_num)
  have hsmall := div_le_div_of_nonneg_left hnn.le (by norm_num : (0:ℝ) < 1000) hEll
  dsimp [A] at hA
  nlinarith only [hA, hm, hz, hy, hw, hsmall, hkc, hnn]

end SparseInverse
