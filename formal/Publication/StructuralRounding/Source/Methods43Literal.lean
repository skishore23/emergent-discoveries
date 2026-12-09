import Publication.StructuralRounding.Source.Methods43Price

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks LinearResidual
open scoped BigOperators

def coverLiteralSize (l h r : ℕ) (E : TripartiteIncidence l h r) :=
  15 + 20*l + 26*h + 6*r + 6*incidenceCount E

theorem native_of_exact_size
    (size : ∀ {l h r n : ℕ} (E : TripartiteIncidence l h r)
      (enc : ChainCore l (2*h+l) r ≃ Fin n) (N : ℕ),
      SeparatedMarks.Token (sourceGraph (coverAttachments E) enc) ≃ Fin N →
      N = coverLiteralSize l h r E) : NativeChainCoverTransport := by
  classical
  intro l h r n E enc w hw
  let G := sourceGraph (coverAttachments E) enc
  let p (x : Fin n) := coverPrice w (enc.symm x)
  let U := ownerCost w Finset.univ
  have hnn (x) : 0 ≤ p x := price_nonnegative hw (enc.symm x)
  obtain ⟨_,_,dag,f,hf,hprice,hother,hforward,hback⟩ :=
    chain_cover_transport l h r n E enc w hw
  have hU : U ≤ discardPrice p Finset.univ := by
    change ownerCost w Finset.univ ≤ discardPrice p Finset.univ
    rw [← (hforward Finset.univ).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
  obtain ⟨N,e,words,q,hwords,hq,guard,nn,pos,arc,ord,fwd,rev,_⟩ :=
    native_separated_three_request_transport n G dag p hnn
  have hN := size E enc N e
  subst N
  let F := f.trans (core e)
  have hforward' (C : Finset (CoverVertex l h r)) (hc : TripartiteCover E C) :
      e (.inl (baseTerminal n 0)) ∉ C.map F ∧ e (.inl (baseTerminal n 3)) ∉ C.map F ∧
      ExactRepair words q (C.map F) ∧
      discardPrice (fun x => nativePrice p (e.symm x)) (C.map F) = ownerCost w C := by
    rw [← Finset.map_map]
    obtain ⟨hr,hc'⟩ := fwd (C.map f) ((hforward C).1.mpr hc)
    exact ⟨(mapped_delete_iff e (.inl (baseTerminal n 0))).mpr trivial,
      (mapped_delete_iff e (.inl (baseTerminal n 3))).mpr trivial,
      hr,hc'.trans (hforward C).2⟩
  have hback' (D : Finset (Fin (coverLiteralSize l h r E)))
      (hs : e (.inl (baseTerminal n 0)) ∉ D) (ht : e (.inl (baseTerminal n 3)) ∉ D)
      (hcost : discardPrice (fun x => nativePrice p (e.symm x)) D ≤ U)
      (hr : ExactRepair words q D) :
      ∃ C, TripartiteCover E C ∧ D = C.map F ∧
        discardPrice (fun x => nativePrice p (e.symm x)) D = ownerCost w C := by
    obtain ⟨S,hS,hD,hc⟩ := rev D hs ht (hcost.trans hU) hr
    obtain ⟨C,hC,hSC,hc'⟩ := hback S (hc ▸ hcost) hS
    exact ⟨C,hC,by rw [hD,hSC,Finset.map_map],hc.trans hc'⟩
  refine ⟨e,words,q,F,?_,hwords,hq,guard,arc,ord,?_,nn,?_,?_,hforward',hback',?_⟩
  · intro v
    change core e (f v) = _
    exact congrArg (core e) (hf v)
  · intro v
    change nativePrice p (e.symm (e (.inl (.inl (.inr (f v)))))) = w v
    rw [e.symm_apply_apply]
    exact hprice v
  · intro hw' i
    exact pos (fun x => price_positive hw' (enc.symm x)) i
  · intro x hx
    rcases price_core_or_high p e x with ⟨y,rfl⟩ | hy
    · change U < nativePrice p (e.symm (e (.inl (.inl (.inr y)))))
      rw [e.symm_apply_apply]
      change U < coverPrice w (enc.symm y)
      have hp : coverPrice w (enc.symm y) = U+1 :=
        hother y (fun v hv => hx v (congrArg (core e) hv))
      rw [hp]
      exact lt_add_of_pos_right _ (by decide)
    · change U < nativePrice p (e.symm x)
      rw [hy]
      exact hU.trans_lt (lt_add_of_pos_right _ (by decide))
  · intro budget hb
    constructor
    · rintro ⟨D,hs,ht,hc,hr⟩
      obtain ⟨C,hC,_,he⟩ := hback' D hs ht (hc.trans hb) hr
      exact ⟨C,hC,he ▸ hc⟩
    · rintro ⟨C,hC,hc⟩
      obtain ⟨hs,ht,hr,he⟩ := hforward' C hC
      exact ⟨C.map F,hs,ht,he.symm ▸ hc,hr⟩

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
