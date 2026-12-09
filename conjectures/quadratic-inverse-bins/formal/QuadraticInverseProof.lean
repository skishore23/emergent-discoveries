import QuadraticInverseBudget
import QuadraticNumeric

namespace QuadraticInverse

open ArbitraryAffine (Word)

theorem quadratic_inverse_bound : statement := by
  apply statement_of_uniform_rate
  intro p q inst hq hpq
  obtain ⟨a, b, c, d, ha, hb, hc, _, hparams⟩ :=
    choose_bias_parameters p q (ArbitraryAffine.K p) hq hpq
  refine ⟨a, b, c, d, ha, hb, hc, ?_⟩
  intro n m N hn hN hmn hvalid
  obtain ⟨D, bins, o, rfl, hquad, hpres⟩ := hvalid
  obtain ⟨Q, M, c₀, hdec⟩ := hquad
  have hinj := bin_injective_of_inverse (fun y => Q y y + M y + c₀) hdec
  have hbin : D.card ≤ p^m := by
    simpa [Fintype.card_coe, Word, ZMod.card] using Fintype.card_le_of_injective bins hinj
  obtain ⟨i, j, r, s, hdefect, hcut, hblock, hrate⟩ := hparams n m D.card hN hbin hmn
  apply hrate
  have hbudget := chart_transport_budget hq hpq hN hpres Q M c₀ hdec i j r s
    hdefect hcut hblock
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_assoc] using hbudget

end QuadraticInverse

#print axioms QuadraticInverse.quadratic_inverse_bound
#print QuadraticInverse.statement
