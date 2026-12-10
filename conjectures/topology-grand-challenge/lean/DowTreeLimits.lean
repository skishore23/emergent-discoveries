import DowTreeCutoffs

namespace TopologyChallenge.BernerJuhasz.DowTree

open Set

variable {ι : Type} [LinearOrder ι] (s : BoundingScale ι)

private theorem rank_threshold {S U : Set Node} (h : (S \ U).Finite) :
    ∃ N, ∀ t ∈ S, N ≤ rank t → t ∈ U := by
  obtain ⟨M, hM⟩ := Set.finite_iff_bddAbove.mp (h.image rank)
  refine ⟨M + 1, fun t ht hr => ?_⟩
  by_contra hnot
  exact Nat.not_succ_le_self M (hr.trans (hM ⟨t, ⟨ht, hnot⟩, rfl⟩))

theorem limitHull_idempotent (A : Set Node) :
    limitHull (base s) (limitHull (base s) A) = limitHull (base s) A := by
  classical
  let : TopologicalSpace Node := base s
  apply Subset.antisymm _ (fun _ h => Or.inl h)
  rintro t (ht | ⟨I, hIH, hI, hIt⟩)
  · exact ht
  by_contra hnot
  have hIA' : (I ∩ A).Finite := by
    by_contra hinf
    exact hnot (Or.inr ⟨I ∩ A, inter_subset_right, hinf, hIt.subset inter_subset_left⟩)
  let S := I \ A
  have hsub : I \ (I ∩ A) ⊆ S := fun _ h => ⟨h.1, fun ha => h.2 ⟨h.1, ha⟩⟩
  have hSinf : S.Infinite := (hI.sdiff hIA').mono hsub
  have hSt : @ConvergesAsSet Node (base s) S t := hIt.subset sdiff_subset
  obtain ⟨j, center, hc⟩ := branches s hSinf hSt
  have hrow (n : ℕ) : ∃ J : Set Node,
      J ⊆ A ∩ cone (center n) ∧ J.Infinite ∧ @ConvergesAsSet Node (base s) J (center n) := by
    have hx : center n ∈ limitHull (base s) A := hIH (hc n).1.1
    rcases hx with hxA | ⟨J, hJ, hJinf, hJt⟩
    · exact ((hc n).1.2 hxA).elim
    · have hfinite := hJt _ (cone_open s (center n)) List.suffix_rfl
      exact ⟨J ∩ cone (center n), fun _ h => ⟨hJ h.1, h.2⟩,
        hJinf.inter_of_finite_sdiff hfinite, hJt.subset inter_subset_left⟩
  choose J hJA hJinf hJc using hrow
  have bound (i : ι) (n : ℕ) :
      ∃ N, ∀ u ∈ J n, N ≤ rank u → center n ∈ legal (s.g i) → u ∈ legal (s.g i) := by
    by_cases hc' : center n ∈ legal (s.g i)
    · obtain ⟨N, hN⟩ := rank_threshold ((hJc n) _ (legal_open s i) hc')
      exact ⟨N, fun u hu hn _ => hN u hu hn⟩
    · exact ⟨0, fun _ _ _ h => (hc' h).elim⟩
  choose k hk using bound
  let p := (j.trans (childEmb t)).trans rankEmb
  obtain ⟨δ, row, value, hrowMono, hlevel, hlow⟩ :=
    scaleDiagonal s p (fun n => rank '' J n) k
      (fun n => (hJinf n).image rank_injective.injOn)
  have hlevel' (l : ℕ) : ∃ u ∈ J (row l), rank u = value l := (hlevel l).1
  choose point hpoint hrank using hlevel'
  have hpBranch (l : ℕ) : point l ∈ cone (j (row l) :: t) :=
    (hc (row l)).2.trans (hJA (row l) (hpoint l)).2
  have hpinj : Function.Injective point := by
    intro l m h
    have hm := hpBranch m
    rw [← h] at hm
    exact hrowMono.injective (j.injective (branch_unique (hpBranch l) hm))
  have hpCutoff : range point ⊆ cutoff (s.g δ) t := by
    rintro u ⟨l, rfl⟩
    exact ⟨j (row l), hpBranch l, (hrank l).symm ▸ (hlevel l).2⟩
  apply hnot
  refine Or.inr ⟨range point, ?_, infinite_range_of_injective hpinj, ?_⟩
  · rintro u ⟨l, rfl⟩
    exact (hJA (row l) (hpoint l)).1
  apply converges_of_subbasis
  rintro U (hU | ⟨i, rfl⟩) ht
  · exact (cutoff_respects_core _ hU ht).subset (sdiff_subset_sdiff_left hpCutoff)
  by_cases hi : δ ≤ i
  · exact (finite_sdiff_trans (cutoff_grows s hi t)
      (cutoff_respects_legal (s.inc i).monotone ht)).subset (sdiff_subset_sdiff_left hpCutoff)
  obtain ⟨L, hL⟩ := hlow i (lt_of_not_ge hi)
  let rowEmb : ℕ ↪ ℕ := ⟨row, hrowMono.injective⟩
  let centers := rowEmb.trans center
  have hbadCenters := (hSt _ (legal_open s i) ht).preimage_embedding centers
  refine (((finite_Iio L).union hbadCenters).image point).subset ?_
  rintro u ⟨⟨l, rfl⟩, hu⟩
  refine ⟨l, ?_, rfl⟩
  by_contra hgood
  have hl : L ≤ l := le_of_not_gt (fun hl => hgood (Or.inl hl))
  have hcGood : center (row l) ∈ legal (s.g i) := by
    by_contra hn
    exact hgood (Or.inr ⟨(hc (row l)).1, hn⟩)
  apply hu
  exact hk i (row l) (point l) (hpoint l) ((hL l hl).trans_eq (hrank l).symm) hcGood

theorem refinementInput : RefinementInput Node (base s) cone where
  zeroDimensional := base_zero_dimensional s
  t1 := base_t1 s
  coneClopen := cone_clopen s
  selfMem _ := List.suffix_rfl
  antisymm := cone_antisymm
  ancestorsConverge := ancestors_converge s
  hullIdempotent := limitHull_idempotent s

end TopologyChallenge.BernerJuhasz.DowTree
