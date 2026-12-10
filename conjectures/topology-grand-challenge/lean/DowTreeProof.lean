import DowTreeLimits
import FrechetBridgeProof

namespace TopologyChallenge.BernerJuhasz.DowTree

open Set TopologicalSpace

variable {ι : Type} [LinearOrder ι] (s : BoundingScale ι)

private theorem eventual_children {τ : TopologicalSpace Node}
    {P : Set Node} {t : Node} (hP : @IsOpen Node τ P) (ht : t ∈ P)
    (h : @ConvergesAsSet Node τ (range (childEmb t)) t) :
    ∃ N, ∀ j ≥ N, j :: t ∈ P := by
  obtain ⟨M, hM⟩ := Set.finite_iff_bddAbove.mp ((h _ hP ht).preimage_embedding (childEmb t))
  refine ⟨M + 1, fun j hj => ?_⟩
  by_contra hnot
  exact Nat.not_succ_le_self M (hj.trans (hM ⟨mem_range_self j, hnot⟩))

private theorem escapes_open {τ : TopologicalSpace Node} {P : Set Node}
    (hP : @IsOpen Node τ P) (hne : P.Nonempty)
    (hchild : ∀ t, @ConvergesAsSet Node τ (range (childEmb t)) t) :
    ∃ i, ∀ j ≥ i, ¬ P ⊆ legal (s.g j) := by
  obtain ⟨t, ht⟩ := hne
  have hPinf : P.Infinite := fun hfin =>
    infinite_range_of_injective (childEmb t).injective
      (((hchild t) _ hP ht).of_sdiff hfin)
  let enum := (hPinf.natEmbedding P).trans (Function.Embedding.subtype (· ∈ P))
  have hm (n : ℕ) : enum n ∈ P := (hPinf.natEmbedding P n).property
  choose threshold hthreshold using fun n => eventual_children hP (hm n) (hchild (enum n))
  let p := enum.trans rankEmb
  obtain ⟨i, hi⟩ := scaleRestriction s p univ threshold infinite_univ
  refine ⟨i, fun j hij hsub => ?_⟩
  obtain ⟨N, hN⟩ := s.grows hij
  obtain ⟨n, hn, hnN⟩ := (hi.sdiff ((finite_Iio N).preimage_embedding p)).nonempty
  have hlarge : threshold n ≤ s.g j (p n) :=
    hn.2.le.trans (hN _ (le_of_not_gt hnN))
  exact forbidden_child (enum n) (hsub (hthreshold n _ hlarge))

private theorem uncountable_pi {τ : TopologicalSpace Node} (hle : τ ≤ base s)
    (hchild : ∀ t, @ConvergesAsSet Node τ (range (childEmb t)) t) :
    @LacksCountablePiBase Node τ := by
  classical
  intro B hB hopen
  have makes_open (i : ι) : @IsOpen Node τ (legal (s.g i)) :=
    TopologicalSpace.le_def.mp hle _ (legal_open s i)
  by_cases hne : B.Nonempty
  · obtain ⟨f, hf⟩ := hB.exists_surjective hne
    choose i hi using fun n : ℕ =>
      escapes_open s (hopen (f n) (f n).property).1 (hopen (f n) (f n).property).2 hchild
    obtain ⟨δ, hδ⟩ := s.countablyBounded i
    refine ⟨legal (s.g δ), makes_open δ, ⟨[], legal_root _⟩, fun P hP => ?_⟩
    obtain ⟨n, hn⟩ := hf ⟨P, hP⟩
    simpa [hn] using hi n δ (hδ n)
  · obtain ⟨i, _⟩ := s.unbounded (fun _ => 0)
    exact ⟨legal (s.g i), makes_open i, ⟨[], legal_root _⟩, fun P hP => (hne ⟨P, hP⟩).elim⟩

theorem dowTree : dowTreeStatement := by
  intro ι _ s
  let τ := refined (base s) cone
  let : TopologicalSpace Node := τ
  obtain ⟨hle, hequiv, ht1, hregular, hfu⟩ := treeRefinement Node (base s) cone (refinementInput s)
  have hchild (t : Node) : ConvergesAsSet (range (childEmb t)) t :=
    (hequiv _ _).2 (children_converge s t)
  refine ⟨ht1, hregular, hfu, ?_, ?_, uncountable_pi s hle hchild⟩
  · intro t S hS
    have hOld (n : ℕ) : (S n).Infinite ∧ @ConvergesAsSet Node (base s) (S n) t :=
      ⟨(hS n).1, (hequiv _ _).1 (hS n).2⟩
    obtain ⟨A, hA, hMeet⟩ := cutoffAmalgamation Node ι (base s) (cutoffInput s) t S hOld
    exact ⟨A, (hequiv _ _).2 hA, hMeet⟩
  · intro t hsingle
    have hfin := hchild t _ hsingle (mem_singleton t)
    exact (infinite_range_of_injective (childEmb t).injective) (hfin.of_sdiff (finite_singleton t))

end TopologyChallenge.BernerJuhasz.DowTree

namespace TopologyChallenge.BernerJuhasz

theorem bernerJuhasz : statement := by
  obtain ⟨ι, order, ⟨scale⟩⟩ := boundingScale
  let τ := refined (DowTree.base scale) DowTree.cone
  let : TopologicalSpace DowTree.Node := τ
  obtain ⟨ht1, hregular, hfu, halpha, hcrowded, hpi⟩ := DowTree.dowTree scale
  exact ⟨DowTree.Node, τ, inferInstance, ht1, hregular,
    @frechetGame DowTree.Node τ ht1 hfu inferInstance inferInstance hcrowded halpha hpi⟩

#print axioms DowTree.dowTree
#print axioms bernerJuhasz

end TopologyChallenge.BernerJuhasz
