import QuadraticRate

namespace QuadraticInverse

open Real

/-- Logarithmic budget from polar slicing and the native square theorem. -/
theorem transport_rate_inequality
    (p n m original sliced retained k cost K : ℕ)
    (hp : 1 < p) (horiginal : 0 < original) (hsliced : 0 < sliced)
    (hretained : 0 < retained) (hm : k ≤ m)
    (hslice : original ≤ p^cost * sliced)
    (hsource : sliced ≤ p^k)
    (hfix : sliced ≤ p^(m-k) * retained)
    (hsquare : retained^K * p^k ≤ p^(K*k)) :
    (n:ℝ)*log p ≤ ((n:ℝ)*log p - log original) +
      (K:ℝ)*((m:ℝ)*log p - log original) + ((K:ℝ)+1)*cost*log p := by
  have hpR : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hD : (0:ℝ) < original := by exact_mod_cast horiginal
  have hE : (0:ℝ) < sliced := by exact_mod_cast hsliced
  have hT : (0:ℝ) < retained := by exact_mod_cast hretained
  have hsR : (original:ℝ) ≤ (p:ℝ)^cost * sliced := by exact_mod_cast hslice
  have hsr : (sliced:ℝ) ≤ (p:ℝ)^k := by exact_mod_cast hsource
  have hfR : (sliced:ℝ) ≤ (p:ℝ)^(m-k) * retained := by exact_mod_cast hfix
  have hqR : (retained:ℝ)^K * (p:ℝ)^k ≤ (p:ℝ)^(K*k) := by exact_mod_cast hsquare
  have hls := log_le_log hD hsR
  rw [log_mul (pow_pos hpR _).ne' hE.ne', log_pow] at hls
  have hlt := log_le_log hE hsr
  rw [log_pow] at hlt
  have hlf := log_le_log hE hfR
  rw [log_mul (pow_pos hpR _).ne' hT.ne', log_pow, Nat.cast_sub hm] at hlf
  have hlq := log_le_log (mul_pos (pow_pos hT _) (pow_pos hpR _)) hqR
  rw [log_mul (pow_pos hT _).ne' (pow_pos hpR _).ne',
    log_pow, log_pow, log_pow, Nat.cast_mul] at hlq
  have hK : (0:ℝ) ≤ K := by positivity
  have hkf := mul_le_mul_of_nonneg_left hlf hK
  have hks := mul_le_mul_of_nonneg_left hls (show (0:ℝ) ≤ K+1 by positivity)
  nlinarith only [hlt, hlq, hkf, hks]

end QuadraticInverse
