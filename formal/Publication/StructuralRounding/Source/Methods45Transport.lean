import Publication.StructuralRounding.Source.Methods45Source
import Publication.StructuralRounding.Source.Methods45Geometry

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks FractionalResidual LinearResidual

theorem typed_product_literal_law : TypedProductLiteralLaw := by
  classical
  intro l k r n A enc p hnonneg
  let G := sourceGraph A enc
  obtain ⟨N,e,w,q,hw,hq,guard,arc,ord⟩ := unranked_host_realization (G := G)
  let c := core e
  let price (i : Fin N) := nativePrice p (e.symm i)
  let s := e (.inl (baseTerminal n 0))
  let t := e (.inl (baseTerminal n 3))
  let cap := discardPrice p Finset.univ
  have repair_core (D : Finset (Fin n)) :
      ExactRepair w q (D.map c) ↔ ThreeRequests G D :=
    unranked_native_repair_core e w q guard ord
  have feasible : ThreeRequests G Finset.univ :=
    (typed_product_law l k r n A enc).1 Finset.univ |>.mpr (by
      intro S hs
      cases hs <;> exact ⟨_,Finset.mem_insert_self _ _,Finset.mem_univ _⟩)
  have core_price (i : Fin n) : price (c i) = p i := by
    change nativePrice p (e.symm (e (.inl (.inl (.inr i))))) = p i
    rw [Equiv.symm_apply_apply]
    rfl
  have other_price (i : Fin N) (hi : ∀ j, c j ≠ i) : price i = cap+1 := by
    rcases price_core_or_high p e i with ⟨j,hj⟩ | hp
    · exact (hi j hj).elim
    · exact hp
  have aux_price (i : Fin N) (hi : i ∈ auxSet c) : price i = cap+1 := by
    apply other_price
    intro j hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
  have action (D : Finset (Fin n)) :
      s ∉ D.map c ∧ t ∉ D.map c ∧
      (ExactRepair w q (D.map c) ↔ ThreeRequests G D) ∧
      discardPrice price (D.map c) = discardPrice p D :=
    ⟨(mapped_delete_iff e (.inl (baseTerminal n 0))).mpr trivial,
      (mapped_delete_iff e (.inl (baseTerminal n 3))).mpr trivial,
      repair_core D, sum_core_price p e D⟩
  have recover (F : Finset (Fin N)) (hc : discardPrice price F ≤ cap) (hr : ExactRepair w q F) :
      ∃ D, ThreeRequests G D ∧ F = D.map c ∧ discardPrice price F = discardPrice p D := by
    obtain ⟨D,hD⟩ := within_cap_core p hnonneg e F hc
    exact ⟨D,(repair_core D).mp (hD ▸ hr),hD,
      hD.symm ▸ sum_core_price p e D⟩
  have int_budget (budget : ℚ) : RepairWithin w q s t price budget ↔
      ∃ D, ThreeRequests G D ∧ discardPrice p D ≤ budget := by
    constructor
    · rintro ⟨F,_,_,hc,hr⟩
      by_cases hb : budget ≤ cap
      · obtain ⟨D,hd,_,he⟩ := recover F (hc.trans hb) hr
        exact ⟨D,hd,he ▸ hc⟩
      · exact ⟨Finset.univ,feasible,(le_of_lt (lt_of_not_ge hb) : cap ≤ budget)⟩
    · rintro ⟨D,hd,hc⟩
      obtain ⟨hs,ht,he,hcost⟩ := action D
      exact ⟨D.map c,hs,ht,hcost.symm ▸ hc,he.mpr hd⟩
  have fwd (x : Fin n → ℚ) (hx : OrdinaryPathLP G x) :
      fracNativeCover w q (zeroExtend c x) ∧ massCost price (zeroExtend c x) = massCost p x :=
    ⟨zero_extend_feasible c repair_core hx,mass_cost_zero_extend c p x price core_price aux_price⟩
  have rev (z : Fin N → ℚ) (hz : fracNativeCover w q z) :
      OrdinaryPathLP G (pushMass c z) ∧ massCost p (pushMass c z) + auxMass c z = massCost price z :=
    ⟨push_mass_feasible c ⟨Finset.univ,feasible⟩ repair_core hz,
      mass_cost_push c p z price core_price aux_price⟩
  refine ⟨N,e,w,q,hw,hq,guard,arc,ord,core_price,other_price,action,
    fun F _ _ => recover F,int_budget,⟨fwd,rev⟩,?_⟩
  intro budget
  constructor
  · rintro ⟨x,hx,hcost⟩
    obtain ⟨hz,hz_cost⟩ := fwd x hx
    exact ⟨_,hz,hz_cost.symm ▸ hcost⟩
  · rintro ⟨z,hz,hcost⟩
    obtain ⟨hx,hx_cost⟩ := rev z hz
    have hn : 0 ≤ auxMass c z := Finset.sum_nonneg (fun i _ => hz.1 i)
    exact ⟨_,hx,(le_add_of_nonneg_right hn).trans (hx_cost.symm ▸ hcost)⟩

#print axioms typed_product_literal_law

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
