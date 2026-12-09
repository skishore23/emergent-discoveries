import QuadraticInverseAffineClass
import ArbitraryAffineProof

open scoped BigOperators

namespace QuadraticInverse

open ArbitraryAffine (Domain Word)

theorem unit_windowNoise_pos {p q m : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : 1 < p)
    (i : Fin m) : 0 < Bias.windowNoise q (Pi.single i 1 : Word p m) := by
  classical
  rw [Bias.windowNoise_product]
  apply Finset.prod_pos
  intro j _
  have hqR : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  apply (show (0 : ℚ) < 1 / (q : ℚ)^2 by positivity).trans_le
  apply Bias.letterNoise_step hq hp
  by_cases he : j = i
  · subst j
    exact Or.inr (Pi.single_eq_same i 1)
  · exact Or.inl (Pi.single_eq_of_ne he 1)

/-- When all bin words occur, the window moment is saturated. In particular
every coordinate direction has zero polar operator. -/
theorem polar_zero_of_full_bins {p q n m : ℕ} [Fact (Nat.Prime p)]
    (hq : 2 ≤ q) (hpq : 2*q < p)
    {D : Finset (Word p n)} {b : Domain D → Word p m} {o : Domain D → Fin m → ℝ}
    (h : Preserves q b o) (Q : Bias.Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x, Q (b x) (b x) + M (b x) + a = x.val)
    (hfull : D.card = p^m) : polar Q = 0 := by
  classical
  have hp : 1 < p := by omega
  have hpR : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  let ρ : ℚ := ((2*q-1 : ℕ) : ℚ) / p
  have hρ₀ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hpR.le
  have hρ₁ : ρ < 1 := by
    apply (div_lt_iff₀ hpR).mpr
    rw [one_mul]
    exact_mod_cast (show 2*q-1 < p by omega)
  let f (u : Word p m) := Bias.windowNoise q u * ρ^(Bias.polarRank Q u)
  have hle (u : Word p m) (hu : u ∈ (Finset.univ : Finset (Word p m))) :
      f u ≤ Bias.windowNoise q u := by
    change Bias.windowNoise q u * ρ^(Bias.polarRank Q u) ≤ Bias.windowNoise q u
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hρ₀ hρ₁.le) (Bias.windowNoise_nonneg u)
  have hm := Bias.window_rank_moment (show 1 ≤ q by omega) (show q ≤ p by omega) h Q M a hinv
  change ((D.card : ℚ) / p^m)^2 ≤ ∑ u, f u at hm
  rw [hfull, Nat.cast_pow, div_self (pow_ne_zero _ hpR.ne'), one_pow] at hm
  have hsum := Bias.windowNoise_sum (p := p) (m := m) (show 1 ≤ q by omega) (show q ≤ p by omega)
  have he : (∑ u, f u) = ∑ u : Word p m, Bias.windowNoise q u := by
    apply le_antisymm (Finset.sum_le_sum hle)
    rwa [hsum]
  have hunit (i : Fin m) : polar Q (Pi.single i 1) = 0 := by
    let u : Word p m := Pi.single i 1
    have hu := (Finset.sum_eq_sum_iff_of_le hle).mp he u (Finset.mem_univ _)
    have hr : Bias.polarRank Q u = 0 := by
      by_contra hn
      have hh := mul_lt_mul_of_pos_left (pow_lt_one₀ hρ₀ hρ₁ hn)
        (unit_windowNoise_pos hq hp i)
      change f u < Bias.windowNoise q u * 1 at hh
      rw [mul_one, hu] at hh
      exact (lt_irrefl _ hh)
    change Module.finrank (ZMod p) (LinearMap.range (polar Q u)) = 0 at hr
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  apply LinearMap.ext
  intro x
  have heq : x = ∑ i : Fin m, x i • (Pi.single i 1 : Word p m) := by
    have hs (i : Fin m) : x i • (Pi.single i 1 : Word p m) = Pi.single i (x i) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp_rw [hs]
    exact (LinearMap.sum_single_apply (fun _ : Fin m => ZMod p) x).symm
  conv_lhs => rw [heq]
  simp [map_sum, hunit]

/-- At positive source width and no extra outputs, a quadratic inverse chart
cannot retain the full domain. -/
theorem full_domain_gap {p q n m : ℕ} [Fact (Nat.Prime p)] (hq : 2 ≤ q) (hpq : 2*q < p)
    (hn : 0 < n) (hm : m ≤ n) {D : Finset (Word p n)} {b : Domain D → Word p m}
    {o : Domain D → Fin m → ℝ} (hinv : HasQuadraticInverse b) (hchart : Preserves q b o) :
    D.card < p^n := by
  classical
  have hp : 1 < p := by omega
  obtain ⟨Q, M, a, h⟩ := hinv
  have hbi : Function.Injective b := bin_injective_of_inverse
    (fun y => Q y y + M y + a) h
  have hcard : D.card ≤ p^m := by
    simpa [Fintype.card_coe, Word, ZMod.card] using Fintype.card_le_of_injective b hbi
  by_contra! hnfull
  have hw : n ≤ m := (pow_le_pow_iff_right₀ hp).mp (hnfull.trans hcard)
  have hmEq : m = n := le_antisymm hm hw
  subst m
  have hfull : D.card = p^n := le_antisymm hcard hnfull
  have hz := polar_zero_of_full_bins hq hpq hchart Q M a h hfull
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hh := congrArg ZMod.val hzero
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt (show 2 < p by omega), ZMod.val_zero] at hh
    omega
  have hquad (x : Word p n) : Q x x = 0 := by
    have hh := LinearMap.congr_fun (LinearMap.congr_fun hz x) x
    change Q x x + Q x x = 0 at hh
    rw [← two_smul (ZMod p)] at hh
    exact (smul_eq_zero.mp hh).resolve_left htwo
  have haff (x : Domain D) : M (b x) + a = x.val := by
    simpa only [hquad, zero_add] using h x
  have hbs : Function.Surjective b :=
    ((Fintype.bijective_iff_injective_and_card b).mpr
      ⟨hbi, by simpa [Fintype.card_coe, Word, ZMod.card] using hfull⟩).2
  have hMi : Function.Injective M := by
    intro y z he
    obtain ⟨x, rfl⟩ := hbs y
    obtain ⟨x', rfl⟩ := hbs z
    have hh : x.val = x'.val := by rw [← haff x, ← haff x', he]
    exact congrArg b (Subtype.ext hh)
  let E := LinearEquiv.ofBijective M ⟨hMi, Finite.surjective_of_injective hMi⟩
  let c := - E.symm a
  have hf (x : Domain D) : b x = ArbitraryAffine.bin c E.symm.toLinearMap x := by
    have hh : E (b x) = x.val - a := eq_sub_of_add_eq (haff x)
    change b x = - E.symm a + E.symm x.val
    rw [← E.symm_apply_apply (b x), hh, map_sub]
    abel
  have hpres : ArbitraryAffine.Preserves q c E.symm.toLinearMap o := by
    refine ⟨hchart.1, fun x y hxy => ?_⟩
    obtain ⟨i, hi⟩ := hchart.2 x y hxy
    exact ⟨i, by simpa only [position, ArbitraryAffine.position, hf x, hf y] using hi⟩
  have hb := ArbitraryAffine.square_bound p q n hq hpq D c E.symm o hpres
  rw [hfull, ← pow_mul, Nat.mul_comm n] at hb
  have hpn : 1 < p^n := Nat.one_lt_pow hn.ne' hp
  have hstrict := Nat.mul_lt_mul_of_pos_left hpn (show 0 < p ^ (ArbitraryAffine.K p * n) from Nat.pow_pos (by omega))
  exact (not_lt_of_ge hb) (by simpa only [Nat.mul_one] using hstrict)

end QuadraticInverse
