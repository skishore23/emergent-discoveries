import MetricSpec
import PointProof

namespace SpectralAccumulation

open AsymptoticSpectrumGraphs AsymptoticSpectrumDistance
open Filter

theorem metricUpper (G : Graph) (a b : G.V) (hab : G.graphᶜ.Adj a b)
    (r : ℕ) (hr : 0 < r) :
    asympSpecDistance (confusabilityCone G r) G ≤ fracCover G / r := by
  unfold asympSpecDistance
  apply csSup_le
  · obtain ⟨F⟩ := spectralPoint_nonempty
    exact ⟨_, F, rfl⟩
  · rintro v ⟨F, rfl⟩
    obtain ⟨base, upper⟩ := conePointBounds G a b hab r hr F
    have max : F.eval G ≤ fracCover G := chibar_is_max G F
    rw [abs_of_nonneg (sub_nonneg.mpr base)]
    have h : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    calc
      F.eval (confusabilityCone G r) - F.eval G
          ≤ (((r + 1 : ℕ) : ℝ) / r * F.eval G) - F.eval G := sub_le_sub_right upper _
      _ = F.eval G / r := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [h.ne']; ring
      _ ≤ fracCover G / r := div_le_div_of_nonneg_right max h.le

theorem coneConverges (G : Graph) (a b : G.V) (hab : G.graphᶜ.Adj a b) :
    ConvergesTo (fun n => confusabilityCone G (n + 1)) G := by
  have upper : Tendsto (fun n : ℕ => fracCover G / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (fracCover G)).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n => asympSpecDistance_nonneg _ _)
    (fun n => metricUpper G a b hab (n + 1) (Nat.succ_pos n))

private theorem distanceZeroOfEvalEq (G H : Graph)
    (same : ∀ F : AsymptoticSpectrumGraphs.SpectralPoint, F.eval G = F.eval H) :
    asympSpecDistance G H = 0 := by
  change sSup (spectralDistanceSet G H) = 0
  refine le_antisymm (csSup_le ?_ ?_) (asympSpecDistance_nonneg G H)
  · obtain ⟨F⟩ := spectralPoint_nonempty
    exact ⟨_, F, rfl⟩
  · rintro v ⟨F, rfl⟩
    simp [same F]

theorem isolatedClasses : isolationStatement := by
  intro G noEdge H positive
  obtain ⟨F⟩ := spectralPoint_nonempty
  have distance := spectralPoint_dist_le G H F
  have forward : F.eval G - F.eval H ≤ asympSpecDistance G H :=
    (le_abs_self _).trans distance
  have backward : F.eval H - F.eval G ≤ asympSpecDistance G H := by
    rw [abs_sub_comm] at distance
    exact (le_abs_self _).trans distance
  by_cases genuine : ∃ a b : H.V, H.graphᶜ.Adj a b
  · have hlarge := (spectrumGap H).1 genuine F
    rcases (spectrumGap G).2 noEdge with h₀ | h₁
    · linarith [h₀ F]
    · linarith [h₁ F]
  · rcases (spectrumGap G).2 noEdge with g₀ | g₁ <;>
      rcases (spectrumGap H).2 genuine with h₀ | h₁
    · exact (positive.ne' (distanceZeroOfEvalEq G H fun f => (g₀ f).trans (h₀ f).symm)).elim
    · linarith [g₀ F, h₁ F]
    · linarith [g₁ F, h₀ F]
    · exact (positive.ne' (distanceZeroOfEvalEq G H fun f => (g₁ f).trans (h₁ f).symm)).elim

private theorem gapSumStep (G : Graph) (edge : ∃ a b : G.V, G.graphᶜ.Adj a b)
    (r : ℕ) : gapSum G r < gapSum G (r + 1) := by
  have two : 2 ≤ fracCover G := (spectrumGap G).1 edge chibar_spectralPoint
  unfold gapSum
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (pow_pos (by linarith) _)

private theorem gapSumPos (G : Graph) (edge : ∃ a b : G.V, G.graphᶜ.Adj a b)
    (r : ℕ) (hr : 0 < r) : 0 < gapSum G r := by
  have mono := strictMono_nat_of_lt_succ (gapSumStep G edge)
  simpa only [gapSum, Finset.range_zero, Finset.sum_empty] using mono hr

theorem quantitativeOfTardif (formula : TardifConeFormula) : statement := by
  rintro G ⟨a, b, hab⟩ r hr
  refine ⟨baseCohom G (r + 1) (Nat.succ_pos r), bondingCohom G r hr, ?_,
    metricUpper G a b hab r hr⟩
  have bound := spectralPoint_dist_le (confusabilityCone G r) G chibar_spectralPoint
  change |fracCover (confusabilityCone G r) - fracCover G| ≤ _ at bound
  rw [formula G ⟨a, b, hab⟩ r hr, add_sub_cancel_left] at bound
  exact (le_abs_self _).trans bound

theorem scopeOfTardif (formula : TardifConeFormula) : scopeStatement := by
  intro G
  constructor
  · rintro ⟨a, b, hab⟩
    have edge : ∃ a b : G.V, G.graphᶜ.Adj a b := ⟨a, b, hab⟩
    refine ⟨fun n => confusabilityCone G (n + 1), coneConverges G a b hab, ?_, ?_⟩
    · intro i
      exact (one_div_pos.mpr (gapSumPos G edge (i + 1) (Nat.succ_pos i))).trans_le
        (quantitativeOfTardif formula G edge (i + 1) (Nat.succ_pos i)).2.2.1
    · intro i j ne
      have mono := strictMono_nat_of_lt_succ (gapSumStep G edge)
      have different : gapSum G (i + 1) ≠ gapSum G (j + 1) :=
        fun eq => ne (Nat.succ_inj.mp (mono.injective eq))
      have evalDifferent : fracCover (confusabilityCone G (i + 1)) ≠
          fracCover (confusabilityCone G (j + 1)) := by
        rw [formula G edge (i + 1) (Nat.succ_pos i), formula G edge (j + 1) (Nat.succ_pos j)]
        intro eq
        apply different
        have reciprocal : 1 / gapSum G (i + 1) = 1 / gapSum G (j + 1) := by linarith
        exact inv_injective (by simpa [one_div] using reciprocal)
      exact (abs_pos.mpr (sub_ne_zero.mpr evalDifferent)).trans_le
        (spectralPoint_dist_le _ _ chibar_spectralPoint)
  · rintro ⟨H, converges, positive, _⟩
    by_contra absent
    have almost : ∀ᶠ n in atTop, asympSpecDistance (H n) G < (1 : ℝ) :=
      converges.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, small⟩ := almost.exists
    have large := isolatedClasses G absent (H n)
    rw [asympSpecDistance_symm G (H n)] at large
    exact (not_lt_of_ge (large (positive n))) small

end SpectralAccumulation

#print axioms SpectralAccumulation.metricUpper
#print axioms SpectralAccumulation.coneConverges
#print axioms SpectralAccumulation.isolatedClasses
#print axioms SpectralAccumulation.quantitativeOfTardif
#print axioms SpectralAccumulation.scopeOfTardif
