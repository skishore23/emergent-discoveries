import Publication.NativeFiveHalves.Cycle62NativeCertificate
import Publication.NativeFiveHalves.Cycle62WeightedArcs

namespace Emergent.BoundedFanIn.FiveHalvesCertificate

open NativeSumDeletion
open NativeSumDeletion.CyclicPolynomial (nativeLabelEquiv_apply)
open SumDeletionProof (inPair smallConf)

private theorem pair_contains (s : Finset (Fin 5))
    (h : ∀ a ∈ s, ∀ b ∈ s, smallConf a b) :
    ∃ t, ∀ a ∈ s, inPair t a := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha⟩ := hs
    by_cases hh : ∀ b ∈ s, inPair a b
    · exact ⟨a,hh⟩
    · push Not at hh
      obtain ⟨b,hb,hn⟩ := hh
      have hcases : ∀ a b : Fin 5, smallConf a b → inPair a b ∨ inPair b a := by decide
      have hgeometry : ∀ a b x : Fin 5, inPair b a → ¬ inPair a b →
          smallConf a x → smallConf b x → inPair b x := by decide
      exact ⟨b, fun x hx => hgeometry a b x ((hcases a b (h a ha b hb)).resolve_left hn)
        hn (h a ha x hx) (h b hb x hx)⟩
  · exact ⟨0, fun x hx => (hs ⟨x,hx⟩).elim⟩

def chartWeight {n : ℕ} (j : ZMod 5) (u : (sumDeletionFiveHalves n).Vertex) : ℕ :=
  wordWeight j u.val

private theorem deleted_zero {n : ℕ} (j : ZMod 5) (u : Fin n → Fin 5)
    (h : ¬ ∀ s ∈ ({0} : Finset (Fin 5)), (∑ i, (u i).val) % 5 ≠ s.val) :
    wordWeight j u = 0 := by
  have hz : (∑ i, (u i).val) % 5 = 0 := by simpa using h
  have hsum : nativeWordSum u = 0 := Fin.ext hz
  simp [wordWeight,hsum,nativeLabelEquiv_apply,residueWeight]

theorem chart_mass {n : ℕ} (hn : 0 < n) (j : ZMod 5) :
    letI : Fintype (sumDeletionFiveHalves n).Vertex := (sumDeletionFiveHalves n).finite
    (∑ u : (sumDeletionFiveHalves n).Vertex, chartWeight j u) =
      5^(n-1) * ∑ s : ZMod 5, residueWeight n j s := by
  classical
  let _ : Fintype (sumDeletionFiveHalves n).Vertex := (sumDeletionFiveHalves n).finite
  let keep (u : Fin n → Fin 5) : Prop :=
    ∀ s ∈ ({0} : Finset (Fin 5)), (∑ i, (u i).val) % 5 ≠ s.val
  calc
    _ = ∑ u ∈ Finset.univ.filter keep, wordWeight j u := by
      symm
      exact Finset.sum_subtype _ (fun u => by simp [keep]) (wordWeight j)
    _ = ∑ u : Fin n → Fin 5, wordWeight j u := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : keep u
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, deleted_zero j u h]
    _ = _ := native_mass hn j

theorem chart_clique_mass {n : ℕ} {j : ZMod 5} (hj : ∀ t, signed n t ≤ signed n j)
    (S : Finset (sumDeletionFiveHalves n).Vertex) (hS : IsClique (sumDeletionFiveHalves n) S) :
    (∑ u ∈ S, (chartWeight j u : ℤ)) ≤ 2^n * signed n j - constant n := by
  classical
  have hcoord (i : Fin n) : ∃ t : Fin 5, ∀ u ∈ S, inPair t (u.val i) := by
    let π (u : (sumDeletionFiveHalves n).Vertex) := u.val i
    obtain ⟨t, ht⟩ := pair_contains (S.image π) (by
      intro a ha b hb
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      exact hS u hu v hv i)
    exact ⟨t, fun u hu => ht _ (Finset.mem_image_of_mem _ hu)⟩
  choose t ht using hcoord
  let e : (sumDeletionFiveHalves n).Vertex ↪ (Fin n → Fin 5) :=
    ⟨Subtype.val,Subtype.val_injective⟩
  let box := (Finset.univ : Finset (Fin n → Fin 5)).filter (fun u => ∀ i, inPair (t i) (u i))
  have hsub : S.map e ⊆ box := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ht i x hx⟩
  calc
    _ = ∑ u ∈ S.map e, (wordWeight j u : ℤ) := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ u ∈ box, (wordWeight j u : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Int.natCast_nonneg _)
    _ = ∑ u : {x : Fin n → Fin 5 // ∀ i, inPair (t i) (x i)}, (wordWeight j u.val : ℤ) :=
      Finset.sum_subtype _ (fun u => by simp [box]) _
    _ ≤ _ := by
      rw [box_mass hj]
      have hδ : 0 ≤ delta (j - ∑ i, ((t i).val : ZMod 5)) := by unfold delta; split <;> omega
      omega

theorem sumDeletionFiveHalvesNoNOutputs_proved : SumDeletionFiveHalvesNoNOutputs := by
  classical
  intro n hn
  obtain ⟨j,_,hj0⟩ := Finset.exists_max_image Finset.univ (signed n) Finset.univ_nonempty
  have hj (t : ZMod 5) : signed n t ≤ signed n j := hj0 t (Finset.mem_univ t)
  let _ : Fintype (sumDeletionFiveHalves n).Vertex := (sumDeletionFiveHalves n).finite
  let R := ∑ s : ZMod 5, residueWeight n j s
  let c : ℤ := 2^n * signed n j - constant n
  let C := c.toNat
  let K := 2^(n-1)*R
  have he : (2 : ℤ)*K = 5*c-1 := by
    have hb := residue_mass_balance hj
    change (2 : ℤ) * (2^(n-1) * ∑ s : ZMod 5, (residueWeight n j s : ℤ)) = 5*c-1
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact hb
  have hc : 0 ≤ c := by have := Int.natCast_nonneg K; omega
  have hC : (C:ℤ) = c := Int.toNat_of_nonneg hc
  have hround : 5*C < 2*(K+1) := by omega
  have hR : 0 < R := by
    by_contra! hnR
    have hzero : R = 0 := by omega
    have hK : K = 0 := by simp [K,hzero]
    omega
  have hm := chart_mass (by omega : 0 < n) j
  change (∑ u : (sumDeletionFiveHalves n).Vertex, chartWeight j u) = 5^(n-1)*R at hm
  have hW : 0 < ∑ u : (sumDeletionFiveHalves n).Vertex, chartWeight j u := by
    rw [hm]
    positivity
  have hmass : 2^(n-1) * (∑ u : (sumDeletionFiveHalves n).Vertex, chartWeight j u) =
      5^(n-1)*K := by
    rw [hm]
    unfold K
    ac_rfl
  refine nativeWeightedOneFloorObstruction_proved 5 2 n (by decide) (by decide) hn
    (sumDeletionFiveHalves n) (chartWeight j) C K hW ?_ hround hmass
  intro S hS
  have hb := chart_clique_mass hj S hS
  change (∑ u ∈ S, (chartWeight j u : ℤ)) ≤ c at hb
  rw [← hC] at hb
  exact_mod_cast hb

#print axioms chart_mass
#print axioms chart_clique_mass
#print axioms sumDeletionFiveHalvesNoNOutputs_proved

end Emergent.BoundedFanIn.FiveHalvesCertificate
