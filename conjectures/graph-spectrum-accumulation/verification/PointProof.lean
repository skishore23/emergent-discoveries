import PointSpec
import RateProof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace SpectralAccumulation

open AsymptoticSpectrumGraphs SimpleGraph Filter
open scoped Topology

theorem baseCohom (G : Graph) (r : ℕ) (hr : 0 < r) : G.Cohom (confusabilityCone G r) := by
  let layerZero (x : G.V) : ConeVertex G.V r := some (x, ⟨0, hr⟩)
  refine ⟨layerZero, fun u v hne hn => ?_⟩
  have h := (basePreservesAndReflects G.V G.graphᶜ r hr u v).mp ⟨hne, hn⟩
  change layerZero u ≠ layerZero v ∧ ¬(cone G.graphᶜ r)ᶜ.Adj (layerZero u) (layerZero v)
  rw [← compl_adj, compl_compl]
  exact h

theorem bondingCohom (G : Graph) (r : ℕ) (hr : 0 < r) :
    (confusabilityCone G (r + 1)).Cohom (confusabilityCone G r) := by
  refine ⟨bondMap hr, fun u v hne hn => ?_⟩
  have h : ((cone G.graphᶜ (r + 1))ᶜ)ᶜ.Adj u v := ⟨hne, hn⟩
  rw [compl_compl] at h
  have lifted := bondingPreserves G.V G.graphᶜ r hr u v h
  change (bondMap hr u ≠ bondMap hr v ∧ ¬(cone G.graphᶜ r)ᶜ.Adj (bondMap hr u) (bondMap hr v))
  rw [← compl_adj, compl_compl]
  exact lifted

private theorem eval_power (F : SpectralPoint) (G : Graph) (n : ℕ) :
    F.eval (strongPowerGraph G n) = F.eval G ^ n := by
  rw [← eval_recStrongPowerGraph]
  let equiv := recStrongPowerGraph_iso G n
  exact le_antisymm (F.mono_cohom _ _ (cohomLE_to_cohom equiv.symm.toCohomLE))
    (F.mono_cohom _ _ (cohomLE_to_cohom equiv.toCohomLE))

private theorem root_power_cancel {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (x ^ n) ^ (1 / n : ℝ) = x := by
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx]
  simp only [one_div, mul_inv_cancel₀ hn', Real.rpow_one]

private theorem linear_root (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n : ℝ) * c) ^ (1 / n : ℝ)) atTop (𝓝 1) := by
  have hn := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hcont : ContinuousAt (fun x : ℝ => c ^ x) 0 :=
    Real.continuousAt_const_rpow hc.ne'
  have hc' := hcont.tendsto.comp hinv
  simp only [Real.rpow_zero] at hc'
  simpa only [Function.comp_apply, one_mul, ← Real.mul_rpow (Nat.cast_nonneg _) hc.le]
    using hn.mul hc'

theorem conePointBounds : pointStatement := by
  intro G a b hab r hr F
  refine ⟨F.mono_cohom _ _ (baseCohom G r hr), ?_⟩
  let A : ℝ := ((r + 1 : ℕ) : ℝ) / r
  let C : ℝ := Real.log (r + 1 : ℕ)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have aOne : 1 ≤ A := by
    apply (le_div_iff₀ hr').mpr
    simp [Nat.cast_add]
  have hC : 0 ≤ C := Real.log_nonneg (by exact_mod_cast Nat.succ_pos r)
  have lim := ((linear_root (C + 2) (by linarith)).const_mul A).mul_const (F.eval G)
  simp only [mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [Ioi_mem_atTop 0] with n hn
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have anOne : (1 : ℝ) ≤ A ^ n := one_le_pow₀ aOne
  have copies :
      (trialCount r n : ℝ) ≤ A ^ n * ((n : ℝ) * (C + 2)) := by
    have hexpr : 0 ≤ A ^ n * n * C :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg n)) hC
    have hceil := Nat.ceil_lt_add_one hexpr
    have expand : (trialCount r n : ℝ) = (⌈A ^ n * n * C⌉₊ : ℝ) + 1 := by
      simp only [trialCount, Nat.cast_add, Nat.cast_one, A, C, div_pow]
    rw [expand]
    have extra : (2 : ℝ) ≤ A ^ n * (2 * n) := by
      have g := mul_le_mul anOne (show (2 : ℝ) ≤ 2 * n by linarith) (by norm_num) (by linarith)
      simpa only [one_mul] using g
    nlinarith [extra]
  let Y := (EdgelessGraph (trialCount r n)).strongProduct (strongPowerGraph G n)
  have transfer : (strongPowerGraph (confusabilityCone G r) n).Cohom Y :=
    arithmeticalCover G.V G.graph a b r n hr hab
  have power := F.mono_cohom _ Y transfer
  rw [eval_power] at power
  unfold Y at power
  rw [F.mul_strongProduct, F.normalized, eval_power] at power
  have h := power.trans (mul_le_mul_of_nonneg_right copies (pow_nonneg (F.nonneg G) n))
  have root := Real.rpow_le_rpow (pow_nonneg (F.nonneg (confusabilityCone G r)) n) h
    (div_nonneg zero_le_one (Nat.cast_nonneg n))
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg (by linarith) n)
      (mul_nonneg (Nat.cast_nonneg n) (by linarith))) (pow_nonneg (F.nonneg G) n),
    Real.mul_rpow (pow_nonneg (by linarith) n) (mul_nonneg (Nat.cast_nonneg n) (by linarith)),
    root_power_cancel (F.nonneg (confusabilityCone G r)) hn,
    root_power_cancel (F.nonneg G) hn, root_power_cancel (by linarith : 0 ≤ A) hn] at root
  exact root

theorem spectrumGap : spectrumGapStatement := by
  intro G
  constructor
  · rintro ⟨a, b, hab⟩ F
    let pick (i : Fin 2) := if i.val = 0 then a else b
    have comparison : (EdgelessGraph 2).Cohom G := by
      refine ⟨pick, fun i j different _ => ?_⟩
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact (different (Fin.ext (hi.trans hj.symm))).elim
      · simpa only [pick, if_pos hi, if_neg hj] using hab
      · simpa only [pick, if_neg hi, if_pos hj] using G.graphᶜ.symm hab
      · exact (different (Fin.ext (by omega))).elim
    calc (2 : ℝ) = F.eval (EdgelessGraph 2) := (F.normalized 2).symm
      _ ≤ F.eval G := F.mono_cohom _ _ comparison
  · intro none
    by_cases nonempty : Nonempty G.V
    · right
      obtain ⟨v⟩ := nonempty
      intro F
      have up : G.Cohom (EdgelessGraph 1) := by
        refine ⟨fun _ => (0 : Fin 1), fun a b hne hn => ?_⟩
        exact (none ⟨a, b, ⟨hne, hn⟩⟩).elim
      have down : (EdgelessGraph 1).Cohom G := by
        refine ⟨fun _ => v, fun a b ne _ => ?_⟩
        change Fin 1 at a b
        exact (ne (Subsingleton.elim a b)).elim
      have eq := le_antisymm (F.mono_cohom _ _ up) (F.mono_cohom _ _ down)
      simpa using eq.trans (F.normalized 1)
    · left
      intro F
      have up : G.Cohom (EdgelessGraph 0) := by
        exact ⟨fun v => (nonempty ⟨v⟩).elim, fun v _ _ _ => (nonempty ⟨v⟩).elim⟩
      have eq := le_antisymm (F.mono_cohom _ _ up)
        (F.mono_cohom _ _ (edgelessGraph_zero_cohom_to_any G))
      simpa using eq.trans (F.normalized 0)

end SpectralAccumulation

#print axioms SpectralAccumulation.baseCohom
#print axioms SpectralAccumulation.bondingCohom
#print axioms SpectralAccumulation.conePointBounds
#print axioms SpectralAccumulation.spectrumGap
