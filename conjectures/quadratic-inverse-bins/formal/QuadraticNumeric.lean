import QuadraticNoise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

namespace QuadraticInverse

open Real Bias

private theorem choose_cutoff {p q : ℕ} (hq : 2 ≤ q) (hpq : 2*q < p) :
    ∃ C : ℕ, ((((2*q-1 : ℕ) : ℚ) / p)^C) ≤ 1 / (p:ℚ) := by
  have hp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlt : (((2*q-1 : ℕ) : ℚ) / p) < 1 := by
    apply (div_lt_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast (show 2*q-1 < p by omega)
  obtain ⟨C,hC⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hp) hlt
  exact ⟨C,hC.le⟩

private theorem choose_block {p q T : ℕ} (hq : 2 ≤ q) (hpq : 2*q < p)
    (hT : 0 < T) :
    ∃ s : ℕ, (1+((p:ℚ)-1)*(1-blockWeight p q)^s)^T ≤ p := by
  have hp1 : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hTr : (0:ℚ) < T := by exact_mod_cast hT
  have hε : (0:ℚ) < 1/(2*(T:ℚ)*((p:ℚ)-1)) := by positivity
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hε
    (show 1-blockWeight p q < 1 by linarith [blockWeight_pos (p := p) hq])
  let g : ℚ := 1+((p:ℚ)-1)*(1-blockWeight p q)^s
  have hg : 1 ≤ g := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hp1.le)
      (pow_nonneg (sub_nonneg.mpr (blockWeight_lt_one (p := p) hq).le) _))
  have hg' : g ≤ 1+1/(2*(T:ℚ)) := by
    have hmul := mul_le_mul_of_nonneg_left hs.le (sub_nonneg.mpr hp1.le)
    have he : ((p:ℚ)-1)*(1/(2*(T:ℚ)*((p:ℚ)-1))) = 1/(2*(T:ℚ)) := by
      field_simp [hTr.ne', (sub_pos.mpr hp1).ne']
    rw [he] at hmul
    exact add_le_add_right hmul 1
  have hgR : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg
  have hgR' : (g:ℝ) ≤ 1+1/(2*(T:ℝ)) := by
    have hh : (g:ℝ) ≤ ((1+1/(2*(T:ℚ)):ℚ):ℝ) := Rat.cast_le.mpr hg'
    simpa using hh
  have hTr' : (0:ℝ) < T := by exact_mod_cast hT
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hl₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have hlog : (T:ℝ)*log (g:ℝ) ≤ log (p:ℝ) := by
    have h₁ := log_le_sub_one_of_pos (zero_lt_one.trans_le hgR)
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (show (g:ℝ)-1 ≤ 1/(2*(T:ℝ)) by linarith)) hTr'.le
    have he : (T:ℝ)*(1/(2*(T:ℝ))) = 1/2 := by field_simp
    rw [he] at h₂
    exact h₂.trans (hl₂.trans (log_le_log (by norm_num) hp2))
  refine ⟨s, ?_⟩
  change g^T ≤ p
  have hpR : (0:ℝ) < p := by positivity
  have hreal := (log_le_log_iff (pow_pos (zero_lt_one.trans_le hgR) T) hpR).mp
    (by rwa [log_pow])
  exact_mod_cast hreal

/-- Uniform finite budgets for the bias estimate, with the defect loss absorbed into a rate inequality. -/
theorem choose_bias_parameters (p q K : ℕ) (hq : 2 ≤ q) (hpq : 2*q < p) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      ∀ n m N : ℕ, 0 < N → N ≤ p^m → m ≤ 2*n →
        ∃ i j r s : ℕ,
          2/(p:ℚ)^i ≤ ((N:ℚ)/p^m)^2 ∧
          ((((2*q-1 : ℕ) : ℚ)/p)^r) ≤ 1/(p:ℚ)^i ∧
          (1+((p:ℚ)-1)*(1-blockWeight p q)^s)^m ≤ (p:ℚ)^j ∧
          let F := (n:ℝ)*log p-log N
          let H := (m:ℝ)*log p-log N
          let t := s*(p-1)
          let e := i*t+j+t*r
          (n:ℝ)*log p ≤ F+K*H+((K:ℝ)+1)*9*((e:ℝ)+1)*log p →
          a*n ≤ b*F+c*max 0 ((m:ℝ)-n)+d := by
  let ℓ := log (p:ℝ)
  have hp1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp : (0:ℝ) < p := zero_lt_one.trans hp1
  have hℓ : 0 < ℓ := log_pos hp1
  have h2p : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hlog2 : log 2 ≤ ℓ := log_le_log (by norm_num) h2p
  let T := 36*(K+1)
  have hT : 0 < T := by dsimp [T]; omega
  have hTR : (0:ℝ) < T := by exact_mod_cast hT
  obtain ⟨C,hC⟩ := choose_cutoff hq hpq
  obtain ⟨s,hs⟩ := choose_block hq hpq hT
  let t := s*(p-1)
  let W : ℝ := 9*((K:ℝ)+1)
  let A : ℝ := (t:ℝ)*((C:ℝ)+1)
  let B : ℝ := K+2*W*A
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨ℓ/2, 1+B, B*ℓ, W*(2*A+2)*ℓ, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  intro n m N hN hNm hmn
  let F := (n:ℝ)*ℓ-log N
  let H := (m:ℝ)*ℓ-log N
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hH : 0 ≤ H := by
    have hh : (N:ℝ) ≤ (p:ℝ)^m := by exact_mod_cast hNm
    have hh := log_le_log hNR hh
    rw [log_pow] at hh
    exact sub_nonneg.mpr hh
  let i := ⌈(2*H+log 2)/ℓ⌉₊
  let j := m/T+1
  let r := C*i
  let e := i*t+j+t*r
  have hhalf : 2*H+log 2 ≤ (i:ℝ)*ℓ := by
    exact (div_le_iff₀ hℓ).mp (Nat.le_ceil _)
  have hi : (i:ℝ)*ℓ ≤ 2*H+2*ℓ := by
    have hnum : 0 ≤ 2*H+log 2 := by positivity
    have hb := Nat.ceil_lt_add_one (div_nonneg hnum hℓ.le)
    have hb' := mul_lt_mul_of_pos_right hb hℓ
    change (i:ℝ)*ℓ < ((2*H+log 2)/ℓ+1)*ℓ at hb'
    rw [add_mul, div_mul_cancel₀ _ hℓ.ne', one_mul] at hb'
    linarith
  refine ⟨i,j,r,s,?_,?_,?_,?_⟩
  · have hh : (2:ℝ)/(p:ℝ)^i ≤ ((N:ℝ)/(p:ℝ)^m)^2 := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_div (by norm_num) (pow_pos hp _).ne', log_pow, log_pow,
        log_div hNR.ne' (pow_pos hp _).ne', log_pow]
      change log 2-(i:ℝ)*ℓ ≤ (2:ℝ)*(log N-(m:ℝ)*ℓ)
      change 2*((m:ℝ)*ℓ-log N)+log 2 ≤ (i:ℝ)*ℓ at hhalf
      linarith
    apply (Rat.cast_le (K := ℝ)).mp
    simpa using hh
  · have hρ : (0:ℚ) ≤ ((2*q-1:ℕ):ℚ)/p := by positivity
    dsimp [r]
    rw [pow_mul]
    calc
      _ ≤ (1/(p:ℚ))^i := pow_le_pow_left₀ (pow_nonneg hρ _) hC _
      _ = _ := by rw [div_pow, one_pow]
  · let g : ℚ := 1+((p:ℚ)-1)*(1-blockWeight p q)^s
    have hpR : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hg : 1 ≤ g := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hpR)
        (pow_nonneg (sub_nonneg.mpr (blockWeight_lt_one (p := p) hq).le) _))
    have hmj : m ≤ T*j := by
      have hh := Nat.mod_add_div m T
      have hh' := Nat.mod_lt m hT
      dsimp [j]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    change g^m ≤ (p:ℚ)^j
    calc
      _ ≤ g^(T*j) := pow_le_pow_right₀ hg hmj
      _ = (g^T)^j := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hg) _) hs _
  · dsimp only
    intro hrate
    change (n:ℝ)*ℓ ≤ F+(K:ℝ)*H+((K:ℝ)+1)*9*((e:ℝ)+1)*ℓ at hrate
    have hj : (j:ℝ) ≤ (m:ℝ)/T+1 := by
      have hdiv : ((m/T:ℕ):ℝ)*(T:ℝ) ≤ m := by
        exact_mod_cast Nat.div_mul_le_self m T
      have hdiv := (le_div_iff₀ hTR).mpr hdiv
      simp only [j, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hdiv 1
    have he : (e:ℝ) = A*i+j := by
      simp only [e,r,A,Nat.cast_add,Nat.cast_mul]
      ring
    have heℓ : ((e:ℝ)+1)*ℓ ≤ 2*A*H+(2*A+2)*ℓ+((m:ℝ)/T)*ℓ := by
      rw [he]
      have h₁ := mul_le_mul_of_nonneg_left hi hA
      have h₂ := mul_le_mul_of_nonneg_right hj hℓ.le
      linarith only [h₁,h₂]
    have habsorb : W*((m:ℝ)/T)*ℓ ≤ (n:ℝ)*ℓ/2 := by
      have heq : W*((m:ℝ)/T) = (m:ℝ)/4 := by
        simp only [W,T,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        have hz : (K:ℝ)+1 ≠ 0 := by positivity
        field_simp [hz]
        ring
      rw [heq]
      have hmR : (m:ℝ) ≤ 2*n := by exact_mod_cast hmn
      have hmul := mul_le_mul_of_nonneg_right hmR hℓ.le
      linarith
    have hsource : H ≤ F+ℓ*max 0 ((m:ℝ)-n) := by
      have hh := mul_le_mul_of_nonneg_left (le_max_right 0 ((m:ℝ)-n)) hℓ.le
      dsimp [F,H]
      linarith only [hh]
    have hmul := mul_le_mul_of_nonneg_left heℓ hW
    have hbound := mul_le_mul_of_nonneg_left hsource hB
    change ℓ/2*n ≤ (1+B)*F+B*ℓ*max 0 ((m:ℝ)-n)+W*(2*A+2)*ℓ
    have hrate' : (n:ℝ)*ℓ ≤ F+(K:ℝ)*H+W*(((e:ℝ)+1)*ℓ) := by
      convert hrate using 1
      dsimp [W]
      ring
    dsimp only [B] at hbound ⊢
    linarith only [hrate',hmul,habsorb,hbound]

end QuadraticInverse
