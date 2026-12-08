import ConeSeparation
import MetricProof

namespace SpectralAccumulation

open AsymptoticSpectrumGraphs AsymptoticSpectrumDistance Filter

private theorem decreasingSubsequence (d : ℕ → ℝ) (positive : ∀ i, 0 < d i)
    (limit : Tendsto d atTop (nhds 0)) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ StrictAnti (d ∘ indices) := by
  have step (i : ℕ) : ∃ j, i < j ∧ d j < d i := by
    obtain ⟨N, bound⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds (positive i)))
    refine ⟨max (i + 1) N, ?_, bound _ (le_max_right _ _)⟩
    exact (Nat.lt_succ_self i).trans_le (le_max_left _ _)
  choose next increases decreases using step
  let indices : ℕ → ℕ := Nat.rec 0 (fun _ i => next i)
  refine ⟨indices, strictMono_nat_of_lt_succ (fun n => increases (indices n)), ?_⟩
  exact strictAnti_nat_of_succ_lt (fun n => decreases (indices n))

/-- Exactly the noncomplete finite graph classes are accumulation points of distinct classes. -/
theorem finiteGraphAccumulation : scopeStatement := by
  intro G
  constructor
  · rintro ⟨a, b, edge⟩
    let H : ℕ → Graph := fun n => confusabilityCone G (n + 1)
    let d : ℕ → ℝ := fun n => asympSpecDistance (H n) G
    have positive (n : ℕ) : 0 < d n := by
      have separate : fracCover G < fracCover (H n) := strictConeSeparation G _ (Nat.succ_pos n)
      have bound := spectralPoint_dist_le (H n) G chibar_spectralPoint
      change |fracCover (H n) - fracCover G| ≤ d n at bound
      exact (sub_pos.mpr separate).trans_le ((le_abs_self _).trans bound)
    have converges : Tendsto d atTop (nhds 0) := coneConverges G a b edge
    obtain ⟨indices, increases, decreases⟩ := decreasingSubsequence d positive converges
    refine ⟨H ∘ indices, converges.comp increases.tendsto_atTop, fun n => positive (indices n), ?_⟩
    intro i j distinct
    by_contra! zero
    have swap := asympSpecDistance_symm (H (indices i)) (H (indices j))
    have forward := asympSpecDistance_triangle (H (indices i)) (H (indices j)) G
    have backward := asympSpecDistance_triangle (H (indices j)) (H (indices i)) G
    change asympSpecDistance (H (indices i)) (H (indices j)) ≤ 0 at zero
    have same : d (indices i) = d (indices j) := by
      change asympSpecDistance (H (indices i)) G = asympSpecDistance (H (indices j)) G
      linarith
    exact distinct (decreases.injective same)
  · rintro ⟨H, converges, positive, _⟩
    by_contra absent
    have almost : ∀ᶠ n in atTop, asympSpecDistance (H n) G < (1 : ℝ) :=
      converges.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, small⟩ := almost.exists
    have large := isolatedClasses G absent (H n)
    rw [asympSpecDistance_symm G (H n)] at large
    exact (not_lt_of_ge (large (positive n))) small

end SpectralAccumulation

#print SpectralAccumulation.scopeStatement
#check SpectralAccumulation.finiteGraphAccumulation
#print axioms SpectralAccumulation.finiteGraphAccumulation
