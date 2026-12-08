import MetricSpec
import PointProof

namespace SpectralAccumulation

open AsymptoticSpectrumGraphs SimpleGraph

private theorem optimalPacking {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ p : FractionalIndependentSet G, p.totalWeight = fractionalCliqueCoverNumber G := by
  let feasible : Set (V → ℝ) := Set.Icc 0 1 ∩
    ⋂ C : {C : Finset V // G.IsClique C}, {w | C.val.sum w ≤ 1}
  have compact : IsCompact feasible := by
    apply isCompact_Icc.inter_right
    apply isClosed_iInter
    intro C
    exact isClosed_le (continuous_finsetSum _ (fun v _ => continuous_apply v)) continuous_const
  have nonempty : feasible.Nonempty := by
    use 0
    simp [feasible, zero_le_one]
  obtain ⟨w, ⟨hw, constraints⟩, max⟩ := compact.exists_isMaxOn nonempty
    (continuous_finsetSum Finset.univ (fun v _ => continuous_apply v)).continuousOn
  let p : FractionalIndependentSet G := ⟨w, hw.1, fun C hC => Set.mem_iInter.mp constraints ⟨C, hC⟩⟩
  refine ⟨p, ?_⟩
  rw [lp_duality]
  apply le_antisymm
  · exact le_ciSup ⟨(Fintype.card V : ℝ), by rintro _ ⟨q, rfl⟩; exact q.totalWeight_le_card⟩ p
  · haveI := FractionalIndependentSet.exists_zero G
    apply ciSup_le
    intro q
    apply max
    refine ⟨⟨q.nonneg, ?_⟩, Set.mem_iInter.mpr fun C => q.clique_bound C.val C.property⟩
    intro v
    simpa using q.clique_bound {v} (by simp)

private theorem optimalCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ c : FractionalCliqueCover G, c.totalWeight = fractionalCliqueCoverNumber G := by
  classical
  let base := (FullCliqueCover.nonempty G).some
  let B : ℝ := base.totalWeight
  let feasible : Set (Finset V → ℝ) := Set.Icc 0 (fun _ => B) ∩
    ⋂ v : V, {w | 1 ≤ ((allCliques G).filter (v ∈ ·)).sum w}
  have compact : IsCompact feasible := by
    apply isCompact_Icc.inter_right
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const (continuous_finsetSum _ (fun C _ => continuous_apply C))
  have restrict (c : FullCliqueCover G) (leB : c.totalWeight ≤ B) :
      (fun C => if C ∈ allCliques G then c.weights C else 0) ∈ feasible := by
    constructor
    · constructor
      · intro C
        change 0 ≤ if C ∈ allCliques G then c.weights C else 0
        split_ifs with h
        · exact c.nonneg C h
        · exact le_refl 0
      · intro C
        change (if C ∈ allCliques G then c.weights C else 0) ≤ B
        split_ifs with h
        · exact (Finset.single_le_sum c.nonneg h).trans leB
        · exact base.totalWeight_nonneg
    · apply Set.mem_iInter.mpr
      intro v
      change 1 ≤ ∑ C ∈ (allCliques G).filter (v ∈ ·),
        if C ∈ allCliques G then c.weights C else 0
      convert c.covers v using 1
      exact Finset.sum_congr rfl (fun C h => if_pos (Finset.mem_filter.mp h).1)
  obtain ⟨w, ⟨hw, constraints⟩, min⟩ := compact.exists_isMinOn ⟨_, restrict base le_rfl⟩
    (continuous_finsetSum (allCliques G) (fun C _ => continuous_apply C)).continuousOn
  let c : FullCliqueCover G := ⟨w, fun C _ => hw.1 C, fun v => Set.mem_iInter.mp constraints v⟩
  have compare (d : FullCliqueCover G) (leB : d.totalWeight ≤ B) : c.totalWeight ≤ d.totalWeight := by
    have h := min (restrict d leB)
    change c.totalWeight ≤ ∑ C ∈ allCliques G,
      if C ∈ allCliques G then d.weights C else 0 at h
    rwa [Finset.sum_congr rfl (fun C hm => if_pos hm)] at h
  refine ⟨c.toCover, ?_⟩
  rw [FullCliqueCover.toCover_totalWeight, fractionalCliqueCoverNumber_eq_iInf_full]
  haveI := FullCliqueCover.nonempty G
  apply le_antisymm
  · apply le_ciInf
    intro d
    by_cases h : d.totalWeight ≤ B
    · exact compare d h
    · exact (compare base le_rfl).trans (le_of_lt (lt_of_not_ge h))
  · exact ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact d.totalWeight_nonneg⟩ c

section Cone

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

private noncomputable def layerSupport (p : FractionalIndependentSet G)
    (C : Finset (ConeVertex V r)) (i : Fin r) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => some (v, i) ∈ C ∧ 0 < p.weights v)

private theorem mem_layerSupport (p : FractionalIndependentSet G)
    (C : Finset (ConeVertex V r)) (i : Fin r) (v : V) :
    v ∈ layerSupport p C i ↔ some (v, i) ∈ C ∧ 0 < p.weights v := by
  simp [layerSupport]

private theorem layerCoverage (p : FractionalIndependentSet G)
    (c : FractionalCliqueCover (cone Gᶜ r)ᶜ) (i : Fin r) :
    p.totalWeight ≤ ∑ C ∈ c.cliques, c.weights C * (layerSupport p C i).sum p.weights := by
  classical
  calc
    p.totalWeight ≤ ∑ v : V, p.weights v * (c.cliques.filter (some (v, i) ∈ ·)).sum c.weights := by
      unfold FractionalIndependentSet.totalWeight
      exact Finset.sum_le_sum fun v _ =>
        (mul_one (p.weights v)).symm.trans_le (mul_le_mul_of_nonneg_left (c.covers _) (p.nonneg v))
    _ = ∑ v : V, ∑ C ∈ c.cliques.filter (some (v, i) ∈ ·), p.weights v * c.weights C := by
      simp only [Finset.mul_sum]
    _ = ∑ C ∈ c.cliques,
        ∑ v ∈ Finset.univ.filter (fun v : V => some (v, i) ∈ C), p.weights v * c.weights C := by
      apply Finset.sum_comm'
      intro v C
      simp only [Finset.mem_univ, Finset.mem_filter, true_and]
      exact And.comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      rw [← Finset.sum_mul, mul_comm]
      congr 1
      symm
      apply Finset.sum_subset
      · intro v h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_layerSupport p C i v).mp h).1⟩
      · intro v hv absent
        apply le_antisymm _ (p.nonneg v)
        by_contra! positive
        exact absent ((mem_layerSupport p C i v).mpr ⟨(Finset.mem_filter.mp hv).2, positive⟩)

private theorem layerTight (p : FractionalIndependentSet G)
    (c : FractionalCliqueCover (cone Gᶜ r)ᶜ) (equal : p.totalWeight = c.totalWeight)
    (i : Fin r) (bounded : ∀ C ∈ c.cliques, 0 < c.weights C →
      (layerSupport p C i).sum p.weights ≤ 1) :
    ∀ C ∈ c.cliques, 0 < c.weights C → (layerSupport p C i).sum p.weights = 1 := by
  intro C hC positive
  apply le_antisymm (bounded C hC positive)
  by_contra! slack
  have sum_lt : (∑ D ∈ c.cliques, c.weights D * (layerSupport p D i).sum p.weights) <
      ∑ D ∈ c.cliques, c.weights D * 1 := by
    apply Finset.sum_lt_sum
    · intro D hD
      rcases (c.nonneg D hD).eq_or_lt with zero | pos
      · simp [← zero]
      · exact mul_le_mul_of_nonneg_left (bounded D hD pos) pos.le
    · exact ⟨C, hC, mul_lt_mul_of_pos_left slack positive⟩
  simp only [mul_one] at sum_lt
  change _ < c.totalWeight at sum_lt
  exact (not_lt_of_ge (layerCoverage p c i)) (sum_lt.trans_eq equal.symm)

private theorem baseSupportClique (p : FractionalIndependentSet G) (C : Finset (ConeVertex V r))
    (hC : (cone Gᶜ r)ᶜ.IsClique C) (i : Fin r) (zero : i.val = 0) :
    G.IsClique (layerSupport p C i) := by
  intro u hu v hv distinct
  have inC (x : V) (hx : x ∈ layerSupport p C i) : some (x, i) ∈ C :=
    ((mem_layerSupport p C i x).mp hx).1
  have different : (some (u, i) : ConeVertex V r) ≠ some (v, i) := by simpa using distinct
  have adjacent := hC (inC u hu) (inC v hv) different
  by_contra missing
  exact adjacent.2 ⟨⟨distinct, missing⟩, Or.inl ⟨zero, zero⟩⟩

private theorem nextSupportSubset (p : FractionalIndependentSet G) (C : Finset (ConeVertex V r))
    (hC : (cone Gᶜ r)ᶜ.IsClique C) (i j : Fin r) (consecutive : i.val + 1 = j.val)
    (clique : G.IsClique (layerSupport p C i)) (tight : (layerSupport p C i).sum p.weights = 1) :
    layerSupport p C j ⊆ layerSupport p C i := by
  classical
  intro v hv
  by_contra absent
  obtain ⟨hvC, positive⟩ := (mem_layerSupport p C j v).mp hv
  have enlarged : G.IsClique (↑(insert v (layerSupport p C i)) : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨clique, ?_⟩
    intro u hu distinct
    have huC := ((mem_layerSupport p C i u).mp hu).1
    have different : (some (v, j) : ConeVertex V r) ≠ some (u, i) := by
      simp [distinct]
    have adjacent := hC hvC huC different
    by_contra missing
    exact adjacent.2 ⟨⟨distinct, missing⟩, Or.inr (Or.inr consecutive)⟩
  have bound := p.clique_bound _ enlarged
  rw [Finset.sum_insert absent, tight] at bound
  linarith

private theorem noCoverAtPackingWeight (p : FractionalIndependentSet G)
    (c : FractionalCliqueCover (cone Gᶜ r)ᶜ) (hr : 0 < r) (equal : p.totalWeight = c.totalWeight) :
    False := by
  classical
  have allTight (k : ℕ) (hk : k < r) : ∀ C ∈ c.cliques, 0 < c.weights C →
      G.IsClique (layerSupport p C ⟨k, hk⟩) ∧ (layerSupport p C ⟨k, hk⟩).sum p.weights = 1 := by
    induction k with
    | zero =>
      have clique (C : Finset (ConeVertex V r)) (hC : C ∈ c.cliques) :=
        baseSupportClique p C (c.isClique C hC) ⟨0, hk⟩ rfl
      have tight := layerTight p c equal ⟨0, hk⟩ (fun C hC _ => p.clique_bound _ (clique C hC))
      exact fun C hC positive => ⟨clique C hC, tight C hC positive⟩
    | succ k previous =>
      have hk' : k < r := by omega
      have subset (C : Finset (ConeVertex V r)) (hC : C ∈ c.cliques) (pos : 0 < c.weights C) :=
        nextSupportSubset p C (c.isClique C hC) ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl
          (previous hk' C hC pos).1 (previous hk' C hC pos).2
      have clique (C : Finset (ConeVertex V r)) (hC : C ∈ c.cliques) (pos : 0 < c.weights C) :
          G.IsClique (layerSupport p C ⟨k + 1, hk⟩) :=
        IsClique.subset (subset C hC pos) (previous hk' C hC pos).1
      have tight := layerTight p c equal ⟨k + 1, hk⟩
        (fun C hC pos => p.clique_bound _ (clique C hC pos))
      exact fun C hC pos => ⟨clique C hC pos, tight C hC pos⟩
  let top : Fin r := ⟨r - 1, by omega⟩
  have apexWeight (C : Finset (ConeVertex V r)) (hC : C ∈ c.cliques)
      (apex : none ∈ C) : c.weights C = 0 := by
    by_contra nonzero
    have positive := lt_of_le_of_ne (c.nonneg C hC) (fun eq => nonzero eq.symm)
    have tight := (allTight top.val top.isLt C hC positive).2
    have empty : layerSupport p C top = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have present := ((mem_layerSupport p C top v).mp hv).1
      have adjacent := c.isClique C hC apex present (by simp)
      apply adjacent.2
      change top.val + 1 = r
      dsimp [top]
      omega
    rw [empty, Finset.sum_empty] at tight
    norm_num at tight
  have cover := c.covers none
  have weightZero : (c.cliques.filter (none ∈ ·)).sum c.weights = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    exact apexWeight C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
  rw [weightZero] at cover
  norm_num at cover

end Cone

/-- The cone strictly increases fractional clique cover without the exact Tardif formula. -/
theorem strictConeSeparation (G : Graph) (r : ℕ) (hr : 0 < r) :
    fracCover G < fracCover (confusabilityCone G r) := by
  let H := confusabilityCone G r
  have base : fracCover G ≤ fracCover H := chibar_spectralPoint.mono_cohom _ _ (baseCohom G r hr)
  by_contra! reverse
  have equal := le_antisymm base reverse
  obtain ⟨p, hp⟩ := optimalPacking G.graph
  obtain ⟨c, hc⟩ := optimalCover H.graph
  exact noCoverAtPackingWeight p c hr (hp.trans (equal.trans hc.symm))

end SpectralAccumulation

#print axioms SpectralAccumulation.strictConeSeparation
