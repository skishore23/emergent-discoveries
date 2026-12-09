import Mathlib.Tactic

namespace SemilinearSquare

/-- The two translation estimates combine without any division or rounding. -/
theorem combine_translation_bounds {q L I Δ B T : ℕ}
    (hq : 1 ≤ q) (hL : L = q * (q - 1)) (hI : I + Δ = q ^ 4)
    (hduplicate : I + B * L ≤ L ^ 2 + 2 * q ^ 2)
    (hmissing : I + (q - 1) * L ≤ L ^ 2 + q ^ 2 + B * L + T) :
    5 * q ^ 3 ≤ 2 * Δ + T + 7 * q ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel_right] at hL hmissing
  subst L
  have h := add_le_add hduplicate hmissing
  have he :
      2 * (k + 1) ^ 4 + k * ((k + 1) * k) + 7 * (k + 1) ^ 2 =
        5 * (k + 1) ^ 3 + (2 * ((k + 1) * k) ^ 2 + 3 * (k + 1) ^ 2) + (k + 1) := by
    ring
  omega

/-- Convert the squared estimate for one exponent difference to the required fourth-root scale. -/
theorem norm_bucket_error {m q s Q R D P : ℕ}
    (hs : q ≤ s ^ 4) (hQ : Q ≤ s ^ 2) (hD : D ≤ 8 * q)
    (hP : P ≤ 3 * m * q ^ 3)
    (hlarge : 2 * q ≤ R - (q + D) → (Q - 1) * (R - (q + D)) ^ 2 ≤ 2 * P) :
    R * q * (Q - 1) ≤ 14 * (m + 1) * s ^ 11 := by
  let W := Q - 1
  let U := R - (q + D)
  have hW : W ≤ s ^ 2 := (Nat.sub_le ..).trans hQ
  have hqW : q ^ 2 * W ≤ s ^ 10 := by
    calc
      _ ≤ (s ^ 4) ^ 2 * s ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hW
      _ = _ := by ring
  by_cases hsmall : R ≤ 11 * q
  · calc
      _ ≤ (11 * q) * q * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmall)
      _ = 11 * (q ^ 2 * W) := by ring
      _ ≤ _ := by
        have h₁ := Nat.mul_le_mul_left 11 hqW
        have h₂ : s ^ 10 ≤ s ^ 11 := by
          cases s with
          | zero => decide
          | succ s => exact Nat.pow_le_pow_right (by omega) (by decide)
        have h₃ := Nat.mul_le_mul (show 11 ≤ 14 * (m + 1) by omega) h₂
        exact h₁.trans h₃
  · have hU : 2 * q ≤ U := by dsimp [U]; omega
    have h₂ := hlarge hU
    change W * U ^ 2 ≤ 2 * P at h₂
    have hsq : (U * q * W) ^ 2 ≤ (3 * (m + 1) * s ^ 11) ^ 2 := by
      calc
        _ = (W * U ^ 2) * (q ^ 2 * W) := by ring
        _ ≤ (2 * P) * s ^ 10 := Nat.mul_le_mul h₂ hqW
        _ ≤ (2 * (3 * m * (s ^ 4) ^ 3)) * s ^ 10 := by
          gcongr
          exact hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
        _ = (6 * m) * (s ^ 11) ^ 2 := by ring
        _ ≤ (3 * (m + 1)) ^ 2 * (s ^ 11) ^ 2 := by
          apply Nat.mul_le_mul_right
          nlinarith [Nat.zero_le m]
        _ = _ := by ring
    have hu : U * q * W ≤ 3 * (m + 1) * s ^ 11 := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      omega
    have hR : R ≤ U + 9 * q := by dsimp [U]; omega
    have hs10 : s ^ 10 ≤ s ^ 11 := by
      cases s with
      | zero => decide
      | succ s => exact Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ ≤ (U + 9 * q) * q * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)
      _ = U * q * W + 9 * (q ^ 2 * W) := by ring
      _ ≤ 3 * (m + 1) * s ^ 11 + 9 * s ^ 11 := Nat.add_le_add hu (Nat.mul_le_mul_left _ (hqW.trans hs10))
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)


/-- The near-cubic regime bounds the duplicate budget and the excess of fit incidences. -/
theorem cubic_duplicate_budget {q L I Δ t E : ℕ}
    (hq : 2 ≤ q) (hL : L = q * (q - 1)) (hI : I + Δ = q ^ 4)
    (ht : t ≤ L + 1) (hfit : I + E ≤ q ^ 2 + L * t) (hΔ : Δ ≤ 3 * q ^ 3) :
    L + 1 - t ≤ 8 * q ∧ E ≤ Δ := by
  let D := L + 1 - t
  have htd : t + D = L + 1 := by dsimp [D]; omega
  have hld : L * t + L * D = L * (L + 1) := by rw [← mul_add, htd]
  have hcap : q ^ 2 + L * (L + 1) ≤ q ^ 4 := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel_right] at hL
    rw [hL]
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
  have hbudget : L * D ≤ 3 * q ^ 3 := by omega
  have hmul : 3 * q ^ 3 ≤ L * (8 * q) := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega] at hL
    rw [hL]
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
  have hpos : 0 < L := by rw [hL]; exact Nat.mul_pos (by omega) (by omega)
  exact ⟨Nat.le_of_mul_le_mul_left (hbudget.trans hmul) hpos, by omega⟩

/-- A large bucket lets the quadratic part absorb the linear term. -/
theorem bucket_square_of_agreement {q Q U P : ℕ} {z : ℝ}
    (hQ : 1 ≤ Q) (hq : 2 * q ≤ U) (hz : (U : ℝ) ≤ z)
    (hp : ((Q : ℝ) - 1) * (z ^ 2 - ((q : ℝ) - 1) * z) ≤ P) :
    (Q - 1) * U ^ 2 ≤ 2 * P := by
  have hq' : 2 * (q : ℝ) ≤ U := by exact_mod_cast hq
  have hU : 0 ≤ (U : ℝ) := by positivity
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  have h₁ : (U : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hU hz _
  have h₂ : z ^ 2 ≤ 2 * (z ^ 2 - ((q : ℝ) - 1) * z) := by
    nlinarith [mul_nonneg (show 0 ≤ z by linarith) (show 0 ≤ z - 2 * q by linarith)]
  have hQ' : (0 : ℝ) ≤ (Q : ℝ) - 1 := by exact_mod_cast Nat.zero_le (Q - 1)
  have h := (mul_le_mul_of_nonneg_left (h₁.trans h₂) hQ').trans
    (show ((Q : ℝ) - 1) * (2 * (z ^ 2 - ((q : ℝ) - 1) * z)) ≤ 2 * P by linarith)
  exact_mod_cast h


theorem finish_translation_bound {m q s L I Δ B T : ℕ}
    (hq : 2 ≤ q) (hs : q ≤ s ^ 4)
    (hL : L = q * (q - 1)) (hI : I + Δ = q ^ 4)
    (hduplicate : I + B * L ≤ L ^ 2 + 2 * q ^ 2)
    (hmissing : I + (q - 1) * L ≤ L ^ 2 + q ^ 2 + B * L + T)
    (hT : T ≤ 14 * (m + 1) ^ 2 * s ^ 11) :
    5 * q ^ 3 ≤ 2 * Δ + 21 * (m + 1) ^ 2 * s ^ 11 := by
  have hs1 : 1 ≤ s := by
    by_contra! h
    have hz : s = 0 := by omega
    simp [hz] at hs
    omega
  have hq2 : q ^ 2 ≤ s ^ 11 :=
    (Nat.pow_le_pow_left hs 2).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hs1 (by decide))
  have hm : 1 ≤ (m + 1) ^ 2 := by simpa using Nat.pow_le_pow_left (show 1 ≤ m + 1 by omega) 2
  calc
    _ ≤ 2 * Δ + T + 7 * q ^ 2 := combine_translation_bounds (by omega) hL hI hduplicate hmissing
    _ ≤ 2 * Δ + 14 * (m + 1) ^ 2 * s ^ 11 + (7 * (m + 1) ^ 2) * s ^ 11 :=
      Nat.add_le_add (Nat.add_le_add_left hT _) (Nat.mul_le_mul (by omega) hq2)
    _ = _ := by ring


/-- Shifting the exponent index can only reduce the matched-norm count. -/
theorem shifted_bucket_count_le {ι : Type*} [Fintype ι] (σ : ι ≃ ι) (w : ι → ℕ) :
    ∑ i, w i * w (σ i) ≤ ∑ i, w i ^ 2 := by
  have h (i : ι) : 2 * (w i * w (σ i)) ≤ w i ^ 2 + w (σ i) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((w i : ℤ) - w (σ i))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, σ.sum_comp (fun i => w i ^ 2),
    ← two_mul] at hs
  omega

end SemilinearSquare
