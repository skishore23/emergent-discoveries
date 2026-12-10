import CutoffAmalgamationSpec
import TreeRefinementProof

namespace TopologyChallenge.BernerJuhasz

open Set TopologicalSpace

theorem finite_sdiff_trans {X : Type} {A B C : Set X}
    (hAB : (A \ B).Finite) (hBC : (B \ C).Finite) : (A \ C).Finite := by
  refine (hAB.union hBC).subset ?_
  intro x hx
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨hxB, hx.2⟩
  · exact Or.inl ⟨hx.1, hxB⟩

private theorem eventually_in {X : Type} {S U : Set X}
    (e : ℕ ↪ X) (he : ∀ n, e n ∈ S) (h : (S \ U).Finite) :
    ∃ N, ∀ n ≥ N, e n ∈ U := by
  obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.1 (h.preimage_embedding e)
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hnot
  have hnBad : n ∈ e ⁻¹' (S \ U) := ⟨he n, hnot⟩
  exact (Nat.not_succ_le_self N) (hn.trans (hN hnBad))

theorem cutoffAmalgamation : cutoffAmalgamationStatement := by
  classical
  intro X ι order base c x S hS
  let : TopologicalSpace X := base
  choose i hi using fun r => c.captures (hS r).1 (hS r).2
  obtain ⟨δ, hδ⟩ := c.countablyBounded i
  have hinf (r : ℕ) : (S r ∩ c.cutoff δ x).Infinite := by
    refine (hi r).inter_of_finite_sdiff (t := c.cutoff δ x) ?_ |>.mono ?_
    · exact (c.grows (hδ r) x).subset (sdiff_subset_sdiff_left inter_subset_right)
    · exact fun _ hz => ⟨hz.1.1, hz.2⟩
  let e (r : ℕ) : ℕ ↪ X :=
    ((hinf r).natEmbedding _).trans (Function.Embedding.subtype (· ∈ S r ∩ c.cutoff δ x))
  have he (r n : ℕ) : e r n ∈ S r ∩ c.cutoff δ x := ((hinf r).natEmbedding _ n).property
  have hgen (j : ι) : IsOpen (c.generator j) := by
    change @IsOpen X base (c.generator j)
    exact Eq.mpr (congrArg (fun τ => @IsOpen X τ (c.generator j)) c.generated)
      (isOpen_generateFrom_of_mem (Or.inr (mem_range_self j)))
  have thresholds (j : {j : ι // j < δ}) (r : ℕ) :
      ∃ N, ∀ n ≥ N, x ∈ c.generator j → e r n ∈ c.generator j := by
    by_cases hx : x ∈ c.generator j
    · obtain ⟨N, hN⟩ :=
        eventually_in (e r) (fun n => (he r n).1) ((hS r).2 _ (hgen j) hx)
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ h => (hx h).elim⟩
  choose k hk using thresholds
  obtain ⟨trim, htrim⟩ := c.initialBound δ k
  let tail (r : ℕ) := e r '' Ici (trim r)
  let result := ⋃ r : ℕ, tail r
  have hcut : result ⊆ c.cutoff δ x := by
    intro z hz
    obtain ⟨r, ⟨n, _, rfl⟩⟩ := mem_iUnion.mp hz
    exact (he r n).2
  refine ⟨result, ?_, ?_⟩
  · refine Eq.mpr (congrArg (fun τ => @ConvergesAsSet X τ result x) c.generated) ?_
    apply converges_of_subbasis
    rintro U (hU | ⟨j, rfl⟩) hx
    · exact (c.respectsCore δ U hU x hx).subset (sdiff_subset_sdiff_left hcut)
    by_cases hj : δ ≤ j
    · exact (finite_sdiff_trans (c.grows hj x) (c.respectsIndex j x hx)).subset
        (sdiff_subset_sdiff_left hcut)
    let j' : {j : ι // j < δ} := ⟨j, lt_of_not_ge hj⟩
    obtain ⟨N, hN⟩ := htrim j'
    have hfin : (⋃ r ∈ Iio N, S r \ c.generator j).Finite :=
      (finite_Iio N).biUnion fun r _ => (hS r).2 _ (hgen j) hx
    apply hfin.subset
    intro z hz
    obtain ⟨r, ⟨n, hn, rfl⟩⟩ := mem_iUnion.mp hz.1
    refine mem_iUnion₂.mpr ⟨r, ?_, (he r n).1, hz.2⟩
    by_contra hNr
    have hn' : k j' r ≤ n := (hN r (le_of_not_gt hNr)).trans hn
    exact hz.2 (hk j' r n hn' hx)
  · intro r
    have hrange : (range fun m : ℕ => e r (trim r + m)).Infinite :=
      infinite_range_of_injective (fun _ _ h => Nat.add_left_cancel ((e r).injective h))
    refine hrange.mono ?_
    rintro z ⟨m, rfl⟩
    exact ⟨mem_iUnion.mpr ⟨r, ⟨trim r + m, Nat.le_add_right _ _, rfl⟩⟩, (he r _).1⟩

#print axioms cutoffAmalgamation

end TopologyChallenge.BernerJuhasz
