import Publication.StructuralRounding.Source.Methods36Source
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual

open scoped BigOperators

variable {n N : ℕ}

abbrev auxSet (c : Fin n ↪ Fin N) : Finset (Fin N) := Finset.univ \ Finset.univ.map c

def retainedFor (c : Fin n ↪ Fin N) (S : Finset (Fin n)) : Finset (Fin N) :=
  Finset.univ \ (Finset.univ \ S).map c

theorem core_mem_retained (c : Fin n ↪ Fin N) (S : Finset (Fin n)) (j : Fin n) :
    c j ∈ retainedFor c S ↔ j ∈ S := by
  simp [retainedFor]

theorem retained_partition (c : Fin n ↪ Fin N) (S : Finset (Fin n)) :
    retainedFor c S = S.map c ∪ auxSet c := by
  classical
  ext i
  by_cases h : ∃ j, c j = i
  · obtain ⟨j,rfl⟩ := h
    simp [retainedFor]
  · have noMap (T : Finset (Fin n)) : i ∉ T.map c :=
      fun hi => by
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
        exact h ⟨j,hj⟩
    simp [retainedFor,noMap]

theorem map_aux_disjoint (c : Fin n ↪ Fin N) (S : Finset (Fin n)) :
    Disjoint (S.map c) (auxSet c) := by
  apply Finset.disjoint_left.mpr
  intro i hi ha
  exact (Finset.mem_sdiff.mp ha).2 (Finset.map_subset_map.mpr (Finset.subset_univ S) hi)

theorem zero_extend_core (c : Fin n ↪ Fin N) (x : Fin n → ℚ) (j : Fin n) :
    zeroExtend c x (c j) = x j := by
  classical
  unfold zeroExtend
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

theorem zero_extend_aux (c : Fin n ↪ Fin N) (x : Fin n → ℚ) {i : Fin N}
    (h : i ∈ auxSet c) : zeroExtend c x i = 0 := by
  unfold zeroExtend
  apply Finset.sum_eq_zero
  intro j hj
  have he : c j ≠ i := fun eq =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_map.mpr ⟨j,hj,eq⟩)
  simp [he]

theorem zero_extend_nonnegative (c : Fin n ↪ Fin N) {x : Fin n → ℚ}
    (hx : ∀ j, 0 ≤ x j) (i : Fin N) : 0 ≤ zeroExtend c x i := by
  unfold zeroExtend
  apply Finset.sum_nonneg
  intro j _
  split
  · exact hx _
  · exact le_rfl

theorem original_mass_sum (c : Fin n ↪ Fin N) (z : Fin N → ℚ) (S : Finset (Fin n)) :
    (∑ i ∈ retainedFor c S, z i) = (∑ j ∈ S, z (c j)) + auxMass c z := by
  classical
  rw [retained_partition,Finset.sum_union (map_aux_disjoint c S),Finset.sum_map]
  rfl

theorem mass_cost_partition (c : Fin n ↪ Fin N) (z price : Fin N → ℚ) (p : Fin n → ℚ)
    (core_price : ∀ j, price (c j) = p j)
    (aux_price : ∀ i ∈ auxSet c, price i = discardPrice p Finset.univ + 1) :
    massCost price z =
      massCost p (fun j => z (c j)) + (discardPrice p Finset.univ + 1) * auxMass c z := by
  have h := original_mass_sum c (fun i => price i * z i) Finset.univ
  have hr : retainedFor c Finset.univ = Finset.univ := by simp [retainedFor]
  rw [hr] at h
  unfold massCost auxMass at *
  rw [h,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by rw [core_price])
  · exact Finset.sum_congr rfl (fun i hi => congrArg (fun v => v * z i) (aux_price i hi))

theorem mass_cost_zero_extend (c : Fin n ↪ Fin N) (p x : Fin n → ℚ) (price : Fin N → ℚ)
    (core_price : ∀ j, price (c j) = p j)
    (aux_price : ∀ i ∈ auxSet c, price i = discardPrice p Finset.univ + 1) :
    massCost price (zeroExtend c x) = massCost p x := by
  rw [mass_cost_partition c _ price p core_price aux_price]
  have hz : auxMass c (zeroExtend c x) = 0 :=
    Finset.sum_eq_zero (fun _ hi => zero_extend_aux c x hi)
  simp [hz,massCost,zero_extend_core]

theorem mass_cost_push (c : Fin n ↪ Fin N) (p : Fin n → ℚ) (z price : Fin N → ℚ)
    (core_price : ∀ j, price (c j) = p j)
    (aux_price : ∀ i ∈ auxSet c, price i = discardPrice p Finset.univ + 1) :
    massCost p (pushMass c z) + auxMass c z = massCost price z := by
  rw [mass_cost_partition c z price p core_price aux_price]
  simp only [massCost,pushMass,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    discardPrice,add_mul,one_mul,add_assoc]

#print axioms mass_cost_push

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual
