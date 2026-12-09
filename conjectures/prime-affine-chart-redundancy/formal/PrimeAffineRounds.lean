import PrimeAffineGreedy

namespace PrimeAffine

variable {p r : ℕ} {I : Type*} [DecidableEq I]

theorem word_card [NeZero p] : Fintype.card (Word p r) = p ^ r := by
  simp [Word, ZMod.card]

structure Rounds [NeZero p] (a : I → Word p r) (U : Finset I) (q : ℕ) where
  block : Fin q → Finset I
  rest : Finset I
  rest_subset : rest ⊆ U
  block_subset : ∀ j, block j ⊆ U
  disjoint_block : ∀ j k, j ≠ k → Disjoint (block j) (block k)
  disjoint_rest : ∀ j, Disjoint (block j) rest
  overlap : ∀ j i, i ∈ rest → (subsetSums a (block j)).card ≤
    2 * (subsetSums a (block j) ∩ translate (subsetSums a (block j)) (a i)).card
  cost : U.card ≤ 2 * p * r * q + rest.card

theorem rounds_exists [NeZero p] (a : I → Word p r) (U : Finset I) (q : ℕ) :
    Nonempty (Rounds a U q) := by
  classical
  induction q generalizing U with
  | zero =>
    exact ⟨⟨Fin.elim0, U, le_rfl, (fun j => j.elim0), (fun j => j.elim0), (fun j => j.elim0), (fun j => j.elim0), by simp⟩⟩
  | succ q ih =>
    obtain ⟨T, hTU, hG, hO⟩ := greedySubsetSums a U
    obtain ⟨rec⟩ := ih (U \ T)
    have hS : (subsetSums a T).card ≤ p ^ r := by
      rw [← word_card]
      exact Finset.card_le_univ _
    have hsize : T.card ≤ 2 * p * r :=
      greedyCardBound (hG.trans (by exact_mod_cast hS))
    have hsub : U \ T ⊆ U := Finset.sdiff_subset
    have hdis : Disjoint T (U \ T) := Finset.disjoint_sdiff
    refine ⟨⟨Fin.cons T rec.block, rec.rest, rec.rest_subset.trans hsub, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hTU
      · exact (rec.block_subset k).trans hsub
    · intro j k
      refine Fin.cases ?_ (fun j' => ?_) j
      · refine Fin.cases (fun hn => (hn rfl).elim) (fun k' _ => ?_) k
        exact hdis.mono_right (rec.block_subset k')
      · refine Fin.cases (fun _ => ?_) (fun k' hne => ?_) k
        · exact hdis.symm.mono_left (rec.block_subset j')
        · exact rec.disjoint_block j' k' (fun he => hne (congrArg Fin.succ he))
    · intro j
      exact Fin.cases (hdis.mono_right rec.rest_subset) rec.disjoint_rest j
    · intro j
      refine Fin.cases (fun i hi => ?_) rec.overlap j
      exact hO i (rec.rest_subset hi)
    · have hc := Finset.card_sdiff_add_card_eq_card hTU
      rw [Nat.mul_succ]
      have := rec.cost
      omega

end PrimeAffine
