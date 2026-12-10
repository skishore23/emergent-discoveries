import SomewhereDenseSpec
import GameReductionSpec
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases

namespace TopologyChallenge.SomewhereDense

open Set Topology

def LocallyLacks (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (B : Set (Set X)), B.Countable → (∀ U ∈ B, IsOpen U ∧ U.Nonempty) →
    ∀ V : Set X, IsOpen V → V.Nonempty →
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∀ U ∈ B, ¬ U ⊆ W

private def Good {X : Type} [TopologicalSpace X] (V : Set X) : Prop :=
  IsOpen V ∧ ∃ B : Set (Set X), B.Countable ∧
    (∀ U ∈ B, IsOpen U ∧ U.Nonempty) ∧
    ∀ W : Set X, IsOpen W → W.Nonempty → W ⊆ V → ∃ U ∈ B, U ⊆ W

theorem exists_localCore {X : Type} [TopologicalSpace X] [Countable X]
    (lack : BernerJuhasz.LacksCountablePiBase X) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ LocallyLacks W := by
  classical
  let G : Set X := ⋃₀ {V | Good V}
  have Gnot : ¬ Dense G := by
    intro hG
    have hV (x : G) : ∃ V : Set X, Good V ∧ x.val ∈ V := mem_sUnion.mp x.property
    choose V hGood hmem using hV
    choose B hcount hopen hbase using fun x => (hGood x).2
    obtain ⟨W, Wopen, Wne, hW⟩ := lack (⋃ x, B x) (countable_iUnion hcount) (by
      intro U hU
      obtain ⟨x, hx⟩ := mem_iUnion.mp hU
      exact hopen x U hx)
    obtain ⟨x, hxG, hxW⟩ := hG.exists_mem_open Wopen Wne
    let y : G := ⟨x, hxG⟩
    obtain ⟨U, hU, hsub⟩ := hbase y (W ∩ V y) (Wopen.inter (hGood y).1)
      ⟨x, hxW, hmem y⟩ inter_subset_right
    exact hW U (mem_iUnion.mpr ⟨y, hU⟩) (hsub.trans inter_subset_left)
  let W := (closure G)ᶜ
  have Wopen : IsOpen W := isClosed_closure.isOpen_compl
  have Wne : W.Nonempty := by
    by_contra h
    exact Gnot fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
  refine ⟨W, Wopen, Wne, ?_⟩
  intro B Bcount Bopen V Vopen Vne
  by_contra h
  push Not at h
  let i : W → X := Subtype.val
  have oi : IsOpenMap i := Wopen.isOpenEmbedding_subtypeVal.isOpenMap
  have good : Good (i '' V) := by
    refine ⟨oi V Vopen, (fun U : Set W => i '' U) '' B, Bcount.image _, ?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ⟨oi U (Bopen U hU).1, (Bopen U hU).2.image i⟩
    · intro A Ao An Asub
      have Ai : IsOpen (i ⁻¹' A) := Ao.preimage continuous_subtype_val
      have Ain : (i ⁻¹' A).Nonempty := by
        obtain ⟨a, ha⟩ := An
        obtain ⟨x, _, rfl⟩ := Asub ha
        exact ⟨x, ha⟩
      have Avis : i ⁻¹' A ⊆ V := by
        intro x hx
        obtain ⟨y, hy, heq⟩ := Asub hx
        exact (Subtype.ext heq : y = x) ▸ hy
      obtain ⟨U, Um, Us⟩ := h _ Ai Ain Avis
      exact ⟨i '' U, mem_image_of_mem _ Um, image_subset_iff.mpr Us⟩
  obtain ⟨x, hx⟩ := Vne
  have xG : x.val ∈ G := mem_sUnion.mpr ⟨i '' V, good, mem_image_of_mem i hx⟩
  exact x.property (subset_closure xG)

private def CellFamily {X : Type} [TopologicalSpace X]
    (B : Set (Set X)) (C : Set (Set X)) : Prop :=
  (∀ U ∈ C, (interior U).Nonempty ∧ closure (interior U) = U) ∧ C.PairwiseDisjoint id ∧
  ∀ F : Set (Set X), F.Finite → F ⊆ C → ∀ U ∈ B, ¬ U ⊆ ⋃₀ F

private lemma cells_maximal {X : Type} [TopologicalSpace X] (B : Set (Set X))
    (Bne : ∀ U ∈ B, (U : Set X).Nonempty) :
    ∃ C, Maximal (CellFamily B) C := by
  refine zorn_subset {C | CellFamily B C} ?_
  intro c hc chain
  refine ⟨⋃₀ c, ?_, fun C hC => subset_sUnion_of_mem hC⟩
  have hC {C} (h : C ∈ c) : CellFamily B C := hc h
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨C, hm, hu⟩ := mem_sUnion.mp hU
    exact (hC hm).1 U hu
  · intro U hu V hv ne
    obtain ⟨A, ha, hu⟩ := mem_sUnion.mp hu
    obtain ⟨D, hd, hv⟩ := mem_sUnion.mp hv
    rcases chain.total ha hd with had | hda
    · exact (hC hd).2.1 (had hu) hv ne
    · exact (hC ha).2.1 hu (hda hv) ne
  · intro F Ffin Fsub U hu hucover
    by_cases hn : c.Nonempty
    · obtain ⟨D, Dm, FsubD⟩ := chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
        hn Ffin Fsub
      exact (hC Dm).2.2 F Ffin FsubD U hu hucover
    · have eq : c = ∅ := not_nonempty_iff_eq_empty.mp hn
      have UC : U ⊆ ⋃₀ (∅ : Set (Set X)) := hucover.trans (sUnion_mono (by simpa [eq] using Fsub))
      simp only [sUnion_empty] at UC
      exact (Bne U hu).not_subset_empty UC

private lemma dense_cell_interiors {X : Type} [TopologicalSpace X] [RegularSpace X]
    [Countable X] {B C : Set (Set X)} (localLack : LocallyLacks X)
    (Bcount : B.Countable) (Bopen : ∀ U ∈ B, IsOpen U ∧ U.Nonempty)
    (maxC : Maximal (CellFamily B) C) :
    Dense (⋃ U ∈ C, interior U) := by
  classical
  have cC := maxC.prop
  have Ccount : C.Countable := by
    have pC : C.PairwiseDisjoint interior := cC.2.1.mono (fun _ => interior_subset)
    exact pC.countable_of_isOpen (fun _ _ => isOpen_interior) (fun U hU => (cC.1 U hU).1)
  by_contra hn
  let O := (closure (⋃ U ∈ C, interior U))ᶜ
  have One : O.Nonempty := by
    by_contra h
    exact hn fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
  have Oopen : IsOpen O := isClosed_closure.isOpen_compl
  let BF := {F : Set (Set X) | F.Finite ∧ F ⊆ C}
  let R' := image2 (fun (U : Set X) (F : Set (Set X)) => U \ ⋃₀ F) B BF
  have Rc : R'.Countable := Bcount.image2 (countable_ofPred_finite_subset Ccount) _
  have Rcopen : ∀ U ∈ R', IsOpen U ∧ U.Nonempty := by
    rintro _ ⟨U, hu, F, hf, rfl⟩
    have fclosed : IsClosed (⋃₀ F) := hf.1.isClosed_sUnion fun V hv => by
      rw [← (cC.1 V (hf.2 hv)).2]
      exact isClosed_closure
    exact ⟨(Bopen U hu).1.sdiff fclosed, not_subset_iff_exists_mem_notMem.mp
      (cC.2.2 F hf.1 hf.2 U hu)⟩
  obtain ⟨W, Wo, ⟨w, hw⟩, Ws, Wavoid⟩ := localLack R' Rc Rcopen O Oopen One
  obtain ⟨V, ⟨hv, Vo⟩, Vs⟩ := (hasBasis_opens_closure w).mem_iff.mp (Wo.mem_nhds hw)
  let K := closure V
  have Ksub : K ⊆ O := Vs.trans Ws
  have Vint : V ⊆ interior K := Vo.subset_interior_closure
  have Kne : (interior K).Nonempty := ⟨w, Vint hv⟩
  have Kreg : closure (interior K) = K :=
    (closure_minimal interior_subset isClosed_closure).antisymm (closure_mono Vint)
  have Kdisj (U : Set X) (hU : U ∈ C) : Disjoint K U := by
    apply disjoint_left.mpr
    intro x hxK hxU
    apply Ksub hxK
    rw [← (cC.1 U hU).2] at hxU
    exact closure_mono (subset_iUnion₂ U hU) hxU
  have Knot : K ∉ C := fun h => (disjoint_left.mp (Kdisj K h))
    (interior_subset (Vint hv)) (interior_subset (Vint hv))
  have addK : CellFamily B (insert K C) := by
    refine ⟨?_, ?_, ?_⟩
    · intro U hU
      rcases mem_insert_iff.mp hU with rfl | hU
      · exact ⟨Kne, Kreg⟩
      · exact cC.1 U hU
    · intro U hU V hV hne
      rcases mem_insert_iff.mp hU with rfl | hU
      · rcases mem_insert_iff.mp hV with rfl | hV
        · exact (hne rfl).elim
        · exact Kdisj V hV
      · rcases mem_insert_iff.mp hV with rfl | hV
        · exact (Kdisj U hU).symm
        · exact cC.2.1 hU hV hne
    · intro F Ffin Fsub U hU hcover
      let G := F \ {K}
      have Gsub : G ⊆ C := by
        intro J hJ
        rcases mem_insert_iff.mp (Fsub hJ.1) with h | h
        · exact (hJ.2 (mem_singleton_iff.mpr h)).elim
        · exact h
      apply Wavoid (U \ ⋃₀ G) ⟨U, hU, G, ⟨Ffin.subset sdiff_subset, Gsub⟩, rfl⟩
      intro x hx
      obtain ⟨J, hJ, hxJ⟩ := mem_sUnion.mp (hcover hx.1)
      by_cases h : J = K
      · subst J
        exact Vs hxJ
      · exact (hx.2 (mem_sUnion.mpr ⟨J, ⟨hJ, h⟩, hxJ⟩)).elim
  exact Knot ((maxC.eq_of_ge addK (subset_insert _ _)) ▸ mem_insert K C)

theorem dense_open_leaves_choices {X : Type} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    [Countable X] (localLack : LocallyLacks X) (crowded : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (B : Set (Set X)) (Bcount : B.Countable) (Bopen : ∀ U ∈ B, IsOpen U ∧ U.Nonempty) :
    ∃ D : Set X, IsOpen D ∧ Dense D ∧ ∀ U ∈ B, (U \ D).Nonempty := by
  classical
  by_cases Bne : B.Nonempty
  · obtain ⟨C, maxC⟩ := cells_maximal B fun U hU => (Bopen U hU).2
    have cC := maxC.prop
    have denseC := dense_cell_interiors localLack Bcount Bopen maxC
    have pC : C.PairwiseDisjoint interior := cC.2.1.mono (fun _ => interior_subset)
    have Ccount := pC.countable_of_isOpen (fun _ _ => isOpen_interior)
      (fun U hU => (cC.1 U hU).1)
    let : Countable C := Ccount.to_subtype
    obtain ⟨j, ji⟩ := exists_injective_nat C
    obtain ⟨u, hu⟩ := Bcount.exists_surjective Bne
    let F (n : ℕ) : Set (Set X) := Subtype.val '' (j ⁻¹' Iic n)
    have Ffin (n : ℕ) : (F n).Finite := ((finite_Iic n).preimage ji.injOn).image _
    have Fsub (n : ℕ) : F n ⊆ C := by
      rintro _ ⟨K, _, rfl⟩
      exact K.property
    choose x xin xout using fun n => not_subset_iff_exists_mem_notMem.mp
      (cC.2.2 (F n) (Ffin n) (Fsub n) (u n).val (u n).property)
    let D : Set X := ⋃ K : C, interior K.val \ x '' Iic (j K)
    have Dopen : IsOpen D := isOpen_iUnion fun K =>
      isOpen_interior.sdiff (((finite_Iic (j K)).image x).isClosed)
    have Ddense : Dense D := by
      refine dense_iff_inter_open.mpr fun V Vo Vne => ?_
      obtain ⟨z, hzV, hzC⟩ := denseC.inter_open_nonempty V Vo Vne
      obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.mp hzC
      have hN : (interior K ∩ V).Infinite := by
        intro hf
        obtain ⟨y, _, hy⟩ := exists_isOpen_singleton_of_isOpen_finite hf
          ⟨z, hzK, hzV⟩ (isOpen_interior.inter Vo)
        exact crowded y hy
      have hdiff := (hN.sdiff ((finite_Iic (j ⟨K, hK⟩)).image x)).nonempty
      obtain ⟨y, hy, hyx⟩ := hdiff
      exact ⟨y, hy.2, mem_iUnion.mpr ⟨⟨K, hK⟩, hy.1, hyx⟩⟩
    refine ⟨D, Dopen, Ddense, fun U hU => ?_⟩
    obtain ⟨n, hn⟩ := hu ⟨U, hU⟩
    have hxD : x n ∉ D := by
      intro hx
      obtain ⟨K, hxK, hxF⟩ := mem_iUnion.mp hx
      by_cases h : n ≤ j K
      · exact hxF (mem_image_of_mem x h)
      · have hKn : K.val ∈ F n := ⟨K, le_of_lt (lt_of_not_ge h), rfl⟩
        exact xout n (mem_sUnion.mpr ⟨K.val, hKn, interior_subset hxK⟩)
    exact ⟨x n, by simpa [hn] using xin n, hxD⟩
  · exact ⟨univ, isOpen_univ, dense_univ, fun U hU => (Bne ⟨U, hU⟩).elim⟩

end TopologyChallenge.SomewhereDense
