import Publication.StructuralRounding.Source.Methods36Mass
import Publication.StructuralRounding.Source.Methods34Transport

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual

open scoped BigOperators
open SeparatedMarks
open LinearResidual (ExactRepair exact_repair_iff_keep)

variable {n N d : ℕ} {G : FourArcs n} {w : Fin N → Word d} {q : Word d}

theorem forbidden_support_survives {D : Finset (Fin n)} (h : ¬ ThreeRequests G D) :
    ∃ S, ForbiddenSupport G S ∧ ∀ i ∈ S, i ∉ D := by
  classical
  by_contra hn
  apply h
  apply requests_hit_support.mpr
  intro S hs
  by_contra hc
  exact hn ⟨S,hs,fun i hi hd => hc ⟨i,hi,hd⟩⟩

theorem support_infeasible (c : Fin n ↪ Fin N)
    (repair_core : ∀ D : Finset (Fin n), ExactRepair w q (D.map c) ↔ ThreeRequests G D)
    {S : Finset (Fin n)} (hs : ForbiddenSupport G S) :
    ¬ ∃ f, repaired w q f ∧ keptOn (retainedFor c S) f := by
  intro h
  have he : ExactRepair w q ((Finset.univ \ S).map c) := exact_repair_iff_keep.mpr h
  obtain ⟨i,hi,hno⟩ :=
    requests_hit_support.mp ((repair_core (Finset.univ \ S)).mp he) S hs
  exact (Finset.mem_sdiff.mp hno).2 hi

theorem zero_extend_feasible (c : Fin n ↪ Fin N)
    (repair_core : ∀ D : Finset (Fin n), ExactRepair w q (D.map c) ↔ ThreeRequests G D)
    {x : Fin n → ℚ} (hx : OrdinaryPathLP G x) :
    fracNativeCover w q (zeroExtend c x) := by
  classical
  refine ⟨zero_extend_nonnegative c hx.1,?_⟩
  intro S hn
  let D := Finset.univ.filter (fun j => c j ∉ S)
  have not_cut : ¬ ThreeRequests G D := by
    intro h
    obtain ⟨f,hf,hkeep⟩ := exact_repair_iff_keep.mp ((repair_core D).mpr h)
    apply hn
    refine ⟨f,hf,fun i hi => hkeep i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩)⟩
    rintro hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
    exact (Finset.mem_filter.mp hj).2 hi
  obtain ⟨T,hT,survives⟩ := forbidden_support_survives not_cut
  have hsub : T.map c ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    by_contra hn'
    exact survives j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := zeroExtend c x)
    hsub (fun i _ _ => zero_extend_nonnegative c hx.1 i)
  rw [Finset.sum_map] at hsum
  simp only [zero_extend_core] at hsum
  exact (hx.2 T hT).trans hsum

theorem push_mass_feasible (c : Fin n ↪ Fin N) (feasible : ∃ D, ThreeRequests G D)
    (repair_core : ∀ D : Finset (Fin n), ExactRepair w q (D.map c) ↔ ThreeRequests G D)
    {z : Fin N → ℚ} (hz : fracNativeCover w q z) :
    OrdinaryPathLP G (pushMass c z) := by
  have hn : 0 ≤ auxMass c z := Finset.sum_nonneg (fun i _ => hz.1 i)
  refine ⟨?_,?_⟩
  · intro j
    change 0 ≤ z (c j) + auxMass c z
    exact add_nonneg (hz.1 (c j)) hn
  intro S hS
  have hmem := (feasible_source_boundary n G).1.mp feasible S hS
  have hl := hz.2 (retainedFor c S) (support_infeasible c repair_core hS)
  rw [original_mass_sum] at hl
  have hd : auxMass c z ≤ ∑ j ∈ S, auxMass c z := by
    obtain ⟨i,hi⟩ := hmem
    have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun _ : Fin n => auxMass c z)
      (Finset.singleton_subset_iff.mpr hi) (fun _ _ _ => hn)
    simpa only [Finset.sum_singleton] using he
  refine hl.trans ?_
  unfold pushMass
  rw [Finset.sum_add_distrib]
  exact add_le_add_right hd (∑ j ∈ S, z (c j))

theorem native_fractional_three_request_transport : NativeFractionalThreeRequestTransport := by
  intro n G dag feasible p _
  obtain ⟨N,enc,w,q,hw,hq,guard,arc,ord⟩ := host_realization dag
  let c := core enc
  let price (i : Fin N) := nativePrice p (enc.symm i)
  have repair_core (D : Finset (Fin n)) :
      ExactRepair w q (D.map c) ↔ ThreeRequests G D :=
    native_repair_core enc w q guard ord
  have core_price (j : Fin n) : price (c j) = p j := by
    change nativePrice p (enc.symm (enc (.inl (.inl (.inr j))))) = p j
    rw [Equiv.symm_apply_apply]
    rfl
  have aux_price (i : Fin N) (h : i ∈ auxSet c) :
      price i = discardPrice p Finset.univ+1 := by
    rcases price_core_or_high p enc i with ⟨j,hj⟩ | hh
    · exact ((Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)).elim
    · exact hh
  have fwd (x : Fin n → ℚ) (hx : OrdinaryPathLP G x) :
      fracNativeCover w q (zeroExtend c x) ∧ massCost price (zeroExtend c x) = massCost p x :=
    ⟨zero_extend_feasible c repair_core hx,mass_cost_zero_extend c p x price core_price aux_price⟩
  have rev (z : Fin N → ℚ) (hz : fracNativeCover w q z) :
      OrdinaryPathLP G (pushMass c z) ∧ massCost p (pushMass c z) + auxMass c z = massCost price z :=
    ⟨push_mass_feasible c feasible repair_core hz,mass_cost_push c p z price core_price aux_price⟩
  refine ⟨N,enc,w,q,hw,hq,guard,arc,ord,repair_core,⟨fwd,rev⟩,?_⟩
  intro budget
  constructor
  · rintro ⟨x,hx,hcost⟩
    obtain ⟨hz,hz_cost⟩ := fwd x hx
    exact ⟨_,hz,hz_cost.symm ▸ hcost⟩
  · rintro ⟨z,hz,hcost⟩
    obtain ⟨hx,hx_cost⟩ := rev z hz
    have hn : 0 ≤ auxMass c z := Finset.sum_nonneg (fun i _ => hz.1 i)
    exact ⟨_,hx,(le_add_of_nonneg_right hn).trans (hx_cost.symm ▸ hcost)⟩

#print axioms native_fractional_three_request_transport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual
