import DensitySpec
import Mathlib.Data.Real.Pointwise

namespace SpectralAccumulation

open AsymptoticSpectrumDistance AsymptoticSpectrumGraphs AsymptoticSpectrumInfiniteGraphs SimpleGraph

/-- The graph induced on a finite set of original vertices. -/
noncomputable def finiteRestriction (G : InfiniteGraph) (s : Finset G.V) : Graph := by
  classical
  exact { V := {v // v ∈ s}, graph := G.graph.induce (s : Set G.V) }

private theorem inclusionCohom (G : InfiniteGraph) (s : Finset G.V) :
    Cohom (finiteRestriction G s).graph G.graph :=
  ⟨Subtype.val, fun _ _ ne noEdge => ⟨fun eq => ne (Subtype.ext eq), noEdge⟩⟩

noncomputable def finiteSup (F : AsymptoticSpectrumGraphs.SpectralPoint) (G : InfiniteGraph) : ℝ :=
  ⨆ s : Finset G.V, F.eval (finiteRestriction G s)

private theorem finiteSupBound (F : AsymptoticSpectrumGraphs.SpectralPoint) (G : InfiniteGraph) :
    BddAbove (Set.range fun s : Finset G.V => F.eval (finiteRestriction G s)) := by
  obtain ⟨n, h⟩ := InfiniteGraph.cohom_to_edgeless G
  refine ⟨(n : ℝ), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (F.mono_cohom _ (EdgelessGraph n) ((inclusionCohom G s).trans h)).trans_eq (F.normalized n)

private theorem finiteSupGe (F : AsymptoticSpectrumGraphs.SpectralPoint) (K : Graph) (G : InfiniteGraph)
    (hom : Cohom K.graph G.graph) : F.eval K ≤ finiteSup F G := by
  classical
  obtain ⟨f, hf⟩ := hom
  let s : Finset G.V := Finset.univ.image f
  have into : K.Cohom (finiteRestriction G s) := by
    refine ⟨fun v => ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩, ?_⟩
    intro u v hne hn
    obtain ⟨distinct, separate⟩ := hf u v hne hn
    exact ⟨fun eq => distinct (congrArg Subtype.val eq), separate⟩
  exact (F.mono_cohom _ _ into).trans (le_ciSup (finiteSupBound F G) s)

private theorem finiteSupNonneg (F : AsymptoticSpectrumGraphs.SpectralPoint) (G : InfiniteGraph) :
    0 ≤ finiteSup F G := (F.nonneg _).trans (le_ciSup (finiteSupBound F G) ∅)

private theorem finiteSupFinite (F : AsymptoticSpectrumGraphs.SpectralPoint) (K : Graph) :
    finiteSup F (graphToInfiniteGraph K) = F.eval K := by
  apply le_antisymm
  · exact ciSup_le fun s => F.mono_cohom _ _ (inclusionCohom (graphToInfiniteGraph K) s)
  · exact finiteSupGe F K _ (Cohom.refl K.graph)

private theorem finiteSupAdd (F : AsymptoticSpectrumGraphs.SpectralPoint) (G H : InfiniteGraph) :
    finiteSup F (G ⊔∞ H) = finiteSup F G + finiteSup F H := by
  classical
  apply le_antisymm
  · apply ciSup_le
    intro s
    change Finset (G.V ⊕ H.V) at s
    let left := finiteRestriction G s.toLeft
    let right := finiteRestriction H s.toRight
    have into : (finiteRestriction (G ⊔∞ H) s).Cohom (left ⊔ᴳ right) := by
      let f : {v // v ∈ s} → left.V ⊕ right.V := fun v => match v with
        | ⟨.inl a, h⟩ => .inl ⟨a, Finset.mem_toLeft.mpr h⟩
        | ⟨.inr b, h⟩ => .inr ⟨b, Finset.mem_toRight.mpr h⟩
      refine ⟨f, ?_⟩
      rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ different notAdjacent
      · refine ⟨fun eq => different (Subtype.ext ?_), notAdjacent⟩
        exact congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj eq))
      · exact ⟨by simp [f], notAdjacent⟩
      · exact ⟨by simp [f], notAdjacent⟩
      · refine ⟨fun eq => different (Subtype.ext ?_), notAdjacent⟩
        exact congrArg Sum.inr (congrArg Subtype.val (Sum.inr.inj eq))
    calc _ ≤ F.eval (left ⊔ᴳ right) := F.mono_cohom _ _ into
      _ = F.eval left + F.eval right := F.add_disjointUnion _ _
      _ ≤ _ := add_le_add (le_ciSup (finiteSupBound F G) _) (le_ciSup (finiteSupBound F H) _)
  · have pair (s : Finset G.V) (t : Finset H.V) :
        F.eval (finiteRestriction G s) + F.eval (finiteRestriction H t) ≤ finiteSup F (G ⊔∞ H) := by
      rw [← F.add_disjointUnion]
      apply finiteSupGe
      exact InfiniteGraph.cohom_disjointUnion_map
        (G := graphToInfiniteGraph (finiteRestriction G s))
        (H := graphToInfiniteGraph (finiteRestriction H t))
        (G' := G) (H' := H) (inclusionCohom G s) (inclusionCohom H t)
    have first (t : Finset H.V) : finiteSup F G + F.eval (finiteRestriction H t) ≤ finiteSup F (G ⊔∞ H) := by
      rw [← le_sub_iff_add_le]
      exact ciSup_le fun s => le_sub_iff_add_le.mpr (pair s t)
    rw [add_comm, ← le_sub_iff_add_le]
    exact ciSup_le fun t => le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (first t))

private theorem finiteSupMul (F : AsymptoticSpectrumGraphs.SpectralPoint) (G H : InfiniteGraph) :
    finiteSup F (G ⊠∞ H) = finiteSup F G * finiteSup F H := by
  classical
  apply le_antisymm
  · apply ciSup_le
    intro s
    change Finset (G.V × H.V) at s
    let left := finiteRestriction G (s.image Prod.fst)
    let right := finiteRestriction H (s.image Prod.snd)
    have into : (finiteRestriction (G ⊠∞ H) s).Cohom (left ⊠ right) := by
      let f : {v // v ∈ s} → left.V × right.V := fun v =>
        (⟨v.val.1, Finset.mem_image_of_mem Prod.fst v.property⟩,
         ⟨v.val.2, Finset.mem_image_of_mem Prod.snd v.property⟩)
      refine ⟨f, fun u v different notAdjacent => ⟨?_, ?_⟩⟩
      · intro eq
        exact different (Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) eq) (congrArg (fun p => p.2.val) eq)))
      · intro adjacent
        exact notAdjacent ⟨fun eq => different (Subtype.ext eq),
          adjacent.2.1.imp (congrArg Subtype.val) id, adjacent.2.2.imp (congrArg Subtype.val) id⟩
    calc _ ≤ F.eval (left ⊠ right) := F.mono_cohom _ _ into
      _ = F.eval left * F.eval right := F.mul_strongProduct _ _
      _ ≤ _ := mul_le_mul (le_ciSup (finiteSupBound F G) _) (le_ciSup (finiteSupBound F H) _)
        (F.nonneg _) (finiteSupNonneg F G)
  · have pair (s : Finset G.V) (t : Finset H.V) :
        F.eval (finiteRestriction G s) * F.eval (finiteRestriction H t) ≤ finiteSup F (G ⊠∞ H) := by
      rw [← F.mul_strongProduct]
      exact finiteSupGe F _ _ (strongProduct_cohom_both (inclusionCohom G s) (inclusionCohom H t))
    rw [finiteSup, Real.iSup_mul_of_nonneg (finiteSupNonneg F H)]
    apply ciSup_le
    intro s
    rw [finiteSup, Real.mul_iSup_of_nonneg (F.nonneg _)]
    exact ciSup_le fun t => pair s t

/-- The least spectral extension, obtained by taking the supremum over finite induced subgraphs. -/
noncomputable def canonicalExtension (F : AsymptoticSpectrumGraphs.SpectralPoint) : SpectralPointInf where
  eval := finiteSup F
  normalized n := (finiteSupFinite F (EdgelessGraph n)).trans (F.normalized n)
  add_disjointUnion := finiteSupAdd F
  mul_strongProduct := finiteSupMul F
  mono_cohom G H hom := ciSup_le fun s => finiteSupGe F _ H ((inclusionCohom G s).trans hom)

theorem canonicalOnFinite (F : AsymptoticSpectrumGraphs.SpectralPoint) (G : Graph) :
    (canonicalExtension F).eval (graphToInfiniteGraph G) = F.eval G := finiteSupFinite F G

end SpectralAccumulation

#print axioms SpectralAccumulation.canonicalExtension
#print axioms SpectralAccumulation.canonicalOnFinite
