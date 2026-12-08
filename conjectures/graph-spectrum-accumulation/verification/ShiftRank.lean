import DensitySpec

namespace SpectralAccumulation

open AsymptoticSpectrumDistance AsymptoticSpectrumInfiniteGraphs AsymptoticSpectrumDuality
open SimpleGraph

private theorem shiftNotFinitelyColorable {C : Type} [Finite C] (color : ShiftVertex → C)
    (proper : ∀ u v, shiftGraph.Adj u v → color u ≠ color v) : False := by
  let outgoing (i : ℕ) : Set C := {c | ∃ j : ℕ, ∃ h : i < j, color ⟨(i, j), h⟩ = c}
  obtain ⟨a, b, ne, equal⟩ := Finite.exists_ne_map_eq_of_infinite outgoing
  have impossible {i j : ℕ} (h : i < j) (same : outgoing i = outgoing j) : False := by
    let u : ShiftVertex := ⟨(i, j), h⟩
    have membership : color u ∈ outgoing i := ⟨j, h, rfl⟩
    rw [same] at membership
    obtain ⟨k, hk, sameColor⟩ := membership
    exact proper u ⟨(j, k), hk⟩ (Or.inl rfl) sameColor.symm
  rcases lt_or_gt_of_ne ne with less | greater
  · exact impossible less equal
  · exact impossible greater equal.symm

private theorem noSmallPowerCover {m n q : ℕ}
    (color : (Fin n → (shiftConfusability m).V) → Fin q)
    (cover : IsCliqueCover (strongPower (shiftConfusability m).graph n) color) : m ^ n ≤ q := by
  classical
  by_contra! tooFew
  let fiber (word : Fin n → Fin m) (v : ShiftVertex) : Fin n → (shiftConfusability m).V :=
    fun i => (word i, v)
  let profile (v : ShiftVertex) : (Fin n → Fin m) → Fin q := fun word => color (fiber word v)
  apply shiftNotFinitelyColorable profile
  intro u v edge same
  have size : Fintype.card (Fin q) < Fintype.card (Fin n → Fin m) := by simpa using tooFew
  obtain ⟨x, y, different, clash⟩ := Fintype.exists_ne_map_eq_of_card_lt (profile u) size
  have equal : color (fiber x u) = color (fiber y v) :=
    clash.trans (congrFun same y)
  obtain ⟨i, diff⟩ : ∃ i, x i ≠ y i := by
    by_contra! equalWords
    exact different (funext equalWords)
  have separated : distinguishability m |>.Adj (fiber x u i) (fiber y v i) := ⟨diff, edge⟩
  rcases cover _ _ equal with sameWord | adjacent
  · exact diff (congrArg Prod.fst (congrFun sameWord i))
  · rcases adjacent.2 i with sameLetter | confusable
    · exact diff (congrArg Prod.fst sameLetter)
    · exact confusable.2 separated

/-- Every strong power needs at least as many cliques as there are words of first coordinates. -/
theorem shiftPowerRankLower (m n : ℕ) :
    m ^ n ≤ infiniteGraphStrassenPreorder.rank ((InfiniteGraphClass.mk (shiftConfusability m)) ^ n) := by
  let G := shiftConfusability m
  let k := infiniteGraphStrassenPreorder.rank ((InfiniteGraphClass.mk G) ^ n)
  have h := infiniteGraphStrassenPreorder.rel_rank ((InfiniteGraphClass.mk G) ^ n)
  change infiniteGraphCohom ((InfiniteGraphClass.mk G) ^ n) (k : InfiniteGraphClass) at h
  rw [infClass_pow_eq_mk, natCast_infGraphClass_eq, infCohom_mk_iff] at h
  have iso := recInfProduct_iso_strongPower G n
  obtain ⟨f, hf⟩ := Cohom.trans (cohom_of_relIso iso.symm) h
  refine noSmallPowerCover f (fun u v eq => ?_)
  by_contra! bad
  exact (hf u v bad.1 bad.2).1 eq

/-- Some infinite spectral point attains at least the first-coordinate alphabet size. -/
theorem shiftSpectralLower (m : ℕ) (hm : 0 < m) :
    ∃ F : SpectralPointInf, (m : ℝ) ≤ F.eval (shiftConfusability m) := by
  let G := shiftConfusability m
  let A := InfiniteGraphClass.mk G
  have rankLower : (m : ℝ) ≤ infiniteGraphStrassenPreorder.asympRank A := by
    rw [infiniteGraphStrassenPreorder.asympRank_eq_iInf]
    apply le_csInf (infiniteGraphStrassenPreorder.asympRankSet_nonempty A)
    rintro _ ⟨n, hn, rfl⟩
    have nPos : 0 < n := hn
    have nReal : 0 < (n : ℝ) := Nat.cast_pos.mpr nPos
    calc (m : ℝ) = (((m : ℝ) ^ n) ^ (1 / (n : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
          field_simp [nReal.ne']
          simp
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) _) (by exact_mod_cast shiftPowerRankLower m n)
        (one_div_nonneg.mpr nReal.le)
  obtain ⟨F, _⟩ := restriction_surjective AsymptoticSpectrumGraphs.chibar_spectralPoint
  let f := infGraphSpectralPointToAbstract F
  haveI : Nonempty (AsymptoticSpectrum infiniteGraphStrassenPreorder) := ⟨f⟩
  have inhabited : Cohom (InfiniteGraph.edgeless 1).graph G.graph := by
    refine ⟨fun _ => (⟨0, hm⟩, ⟨(0, 1), by decide⟩), fun u v ne _ => ?_⟩
    change Fin 1 at u v
    exact (ne (Subsingleton.elim u v)).elim
  have atLeastOne : 1 ≤ F.eval G := by simpa only [F.normalized, Nat.cast_one] using F.mono_cohom _ _ inhabited
  obtain ⟨top, htop⟩ := infiniteGraphStrassenPreorder.asympRank_eq_max_spectrum A ⟨f, atLeastOne⟩
  exact ⟨abstractToInfGraphSpectralPoint top, rankLower.trans_eq htop⟩

end SpectralAccumulation

#print axioms SpectralAccumulation.shiftPowerRankLower
#print axioms SpectralAccumulation.shiftSpectralLower
