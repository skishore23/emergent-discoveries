import Publication.StructuralRounding.Source.Methods43Source

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks
open scoped BigOperators

variable {l h r n : ℕ} {enc : ChainCore l (2*h+l) r ≃ Fin n}
  {w : CoverVertex l h r → ℚ}

theorem price_owner (v : CoverVertex l h r) : coverPrice w (coverOwner v) = w v := by
  classical
  unfold coverPrice
  have hx : ∃ a, coverOwner a = coverOwner v := ⟨v,rfl⟩
  rw [dite_eq_left hx,owner_injective (Classical.choose_spec hx)]

theorem price_other {x : ChainCore l (2*h+l) r} (hx : ∀ v, x ≠ coverOwner v) :
    coverPrice w x = ownerCost w Finset.univ + 1 := by
  classical
  unfold coverPrice
  exact dite_eq_right (fun ⟨v,hv⟩ => hx v hv.symm)

theorem price_nonnegative (hw : ∀ v, 0 ≤ w v) (x : ChainCore l (2*h+l) r) :
    0 ≤ coverPrice w x := by
  classical
  by_cases hx : ∃ v, coverOwner v = x
  · obtain ⟨v,rfl⟩ := hx
    rw [price_owner]
    exact hw v
  · rw [price_other (fun v hv => hx ⟨v,hv.symm⟩)]
    exact add_nonneg (Finset.sum_nonneg (fun v _ => hw v)) (by decide)

theorem price_positive (hw : ∀ v, 0 < w v) (x : ChainCore l (2*h+l) r) :
    0 < coverPrice w x := by
  classical
  by_cases hx : ∃ v, coverOwner v = x
  · obtain ⟨v,rfl⟩ := hx
    rw [price_owner]
    exact hw v
  · rw [price_other (fun v hv => hx ⟨v,hv.symm⟩)]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun v _ => (hw v).le)) (by decide)

theorem chain_cover_transport : ChainCoverTransport := by
  classical
  intro l h r n E enc w hw
  dsimp only
  have hn := Fintype.card_congr enc
  simp [Fintype.card_sum] at hn
  refine ⟨by omega,roles_forward E,chain_cover_dag E enc,ownerEmbed enc,fun _ => rfl,
    ?_,?_,?_,?_⟩
  · intro v
    change coverPrice w (enc.symm (enc (coverOwner v))) = w v
    rw [enc.symm_apply_apply,price_owner]
  · intro x hx
    apply price_other
    intro v he
    exact hx v (by change x = enc (coverOwner v); rw [← he,enc.apply_symm_apply])
  · intro C
    refine ⟨cover_iff_requests E enc C,?_⟩
    unfold discardPrice ownerCost
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro v _
    change coverPrice w (enc.symm (enc (coverOwner v))) = w v
    rw [enc.symm_apply_apply,price_owner]
  · intro D hbudget hreq
    let C := Finset.univ.filter (fun v => ownerEmbed enc v ∈ D)
    have eq : D = C.map (ownerEmbed enc) := by
      ext x
      constructor
      · intro hx
        by_cases he : ∃ v, ownerEmbed enc v = x
        · obtain ⟨v,rfl⟩ := he
          exact Finset.mem_map.mpr ⟨v,by simp [C,hx],rfl⟩
        · exfalso
          have hother : coverPrice w (enc.symm x) = ownerCost w Finset.univ + 1 :=
            price_other (fun v hv => he ⟨v,by change enc (coverOwner v) = x; rw [← hv,enc.apply_symm_apply]⟩)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun a => coverPrice w (enc.symm a)) (Finset.singleton_subset_iff.mpr hx)
            (fun a _ _ => price_nonnegative hw (enc.symm a))
          rw [Finset.sum_singleton,hother] at hle
          exact (not_le_of_gt (lt_add_of_pos_right _ (by decide : (0 : ℚ) < 1))) (hle.trans hbudget)
      · intro hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hv).2
    refine ⟨C,(cover_iff_requests E enc C).mp (eq ▸ hreq),eq,?_⟩
    rw [eq]
    unfold discardPrice ownerCost
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro v _
    change coverPrice w (enc.symm (enc (coverOwner v))) = w v
    rw [enc.symm_apply_apply,price_owner]

#print axioms chain_cover_transport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
