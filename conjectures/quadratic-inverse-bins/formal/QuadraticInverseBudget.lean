import QuadraticInverseFullGap
import AffineInverseTransport
import QuadraticTransportRate

namespace QuadraticInverse

open ArbitraryAffine (Domain Word)
open Real

/-- The strict chart gives the logarithmic budget once the finite cutoff and
mixing inequalities have been chosen. -/
theorem chart_transport_budget {p q n m : ℕ} [Fact (Nat.Prime p)]
    (hq : 2 ≤ q) (hpq : 2*q < p)
    {D : Finset (Word p n)} {b : Domain D → Word p m} {o : Domain D → Fin m → ℝ}
    (hD : 0 < D.card) (hchart : Preserves q b o) (Q : Bias.Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x, Q (b x) (b x) + M (b x) + a = x.val)
    (i j r s : ℕ)
    (hdefect : 2 / (p:ℚ)^i ≤ ((D.card:ℚ) / p^m)^2)
    (hcut : ((((2*q-1 : ℕ) : ℚ) / p)^r) ≤ 1 / (p:ℚ)^i)
    (hblock : (1+((p:ℚ)-1)*(1-Bias.blockWeight p q)^s)^m ≤ (p:ℚ)^j) :
    let t := s*(p-1)
    let e := i*t+j+t*r
    (n:ℝ)*log p ≤ ((n:ℝ)*log p - log D.card) +
      (ArbitraryAffine.K p : ℝ)*((m:ℝ)*log p - log D.card) +
      ((ArbitraryAffine.K p : ℝ)+1)*(9*(e+1) : ℕ)*log p := by
  dsimp only
  let e := i*(s*(p-1))+j+(s*(p-1))*r
  have hbias := Bias.chart_bias hq hpq hchart Q M a hinv i j r s hdefect hcut hblock
  obtain ⟨D₁, hD₁, A, c, hcount, hpres, haff⟩ :=
    affine_class_from_bias (by omega) hchart Q M a hinv e hbias
  obtain ⟨hsource, T, hfix, hsq, hT⟩ :=
    affine_inverse_transport (restrictBins hD₁ b) (restrictOffsets hD₁ o) hq hpq hpres A c haff
  let k := Module.finrank (ZMod p) A.range
  have hk : k ≤ m := by
    have hk' := A.finrank_range_le
    simpa [k, Module.finrank_pi] using hk'
  have hD₁pos : 0 < D₁.card := by
    by_contra! hz
    have hzero := Nat.eq_zero_of_le_zero hz
    rw [hzero, mul_zero] at hcount
    omega
  exact transport_rate_inequality p n m D.card D₁.card T k (9*(e+1))
    (ArbitraryAffine.K p) (by omega) hD hD₁pos (hT hD₁pos) hk hcount hsource hfix hsq

/-- The size predicate for the exact chart class in the pinned statement. -/
def ChartValid (p q n m d : ℕ) : Prop :=
  ∃ (D : Finset (Word p n)) (b : Domain D → Word p m) (o : Domain D → Fin m → ℝ),
    D.card = d ∧ HasQuadraticInverse b ∧ Preserves q b o

theorem chartValid_card {p q n m d : ℕ} [Fact (Nat.Prime p)]
    (h : ChartValid p q n m d) : d ≤ p^n := by
  obtain ⟨D, _, _, rfl, _⟩ := h
  simpa [Word, ZMod.card] using Finset.card_le_univ D

theorem chartValid_full_gap {p q n m d : ℕ} [Fact (Nat.Prime p)]
    (hq : 2 ≤ q) (hpq : 2*q < p) (hn : 0 < n) (hm : m ≤ n)
    (h : ChartValid p q n m d) : d < p^n := by
  obtain ⟨D, b, o, rfl, hi, hc⟩ := h
  exact full_domain_gap hq hpq hn hm hi hc

/-- Conditional assembly from a uniform real-valued rate for the chart class.
The full-domain gap used by the integer conversion is proved above. -/
theorem statement_of_uniform_rate
    (rate : ∀ (p q : ℕ) [Fact (Nat.Prime p)], 2 ≤ q → 2*q < p →
      ∃ a b c d : ℝ, 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        ∀ n m s, 0 < n → 0 < s → m ≤ 2*n → ChartValid p q n m s →
          a * (n:ℝ) ≤ b * ((n:ℝ)*log p - log s) + c * max 0 ((m:ℝ)-n) + d) :
    statement := by
  intro p q inst hq hpq
  obtain ⟨a, b, c, d, ha, hb, hc, hrate⟩ := rate p q hq hpq
  obtain ⟨L, hL, hcount⟩ := integer_exponent_of_rate (show 1 < p by omega)
    (ChartValid p q) ha hb hc
    (fun _ _ _ h => chartValid_card h)
    (fun _ _ _ hn hm h => chartValid_full_gap hq hpq hn hm h)
    hrate
  exact ⟨L, hL, fun n m hwidth D bins o hinv hpres =>
    hcount n m D.card hwidth ⟨D, bins, o, rfl, hinv, hpres⟩⟩

end QuadraticInverse
