import Publication.StructuralRounding.Source.Methods44TypedProductStatement
import Mathlib.Logic.Equiv.Fin.Basic

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open scoped BigOperators
open FractionalResidual RationalGrid SeparatedMarks

set_option maxHeartbeats 900000 in
theorem order_free_rounding (l k r n : ℕ) (A : Attachments l k r)
    (enc : ChainCore l k r ≃ Fin n) (x : Fin n → ℚ)
    (hLP : OrdinaryPathLP (sourceGraph A enc) x) :
    RationalCutDistribution (sourceGraph A enc) x := by
  classical
  obtain ⟨N,m,hN,hm,he⟩ := common_denominator x hLP.1
  let M (v : ChainCore l k r) := m (enc v)
  let L (p : Fin (k+1)) := least (N : ℤ) (fun i => A.enter i p) (fun i => M (left i))
  let R (p : Fin (k+1)) := least (N : ℤ) (A.exitTo p) (fun i => M (right i))
  have hn : 0 ≤ (N : ℤ) := by omega
  have lr (p : Fin (k+1)) : (N : ℤ) ≤ L p + R p + M (pivot p) := by
    apply least_pair hn (hm _) (fun _ => hm _) (fun _ => hm _)
    intro i j hi hj
    have h := scaled_triple hN he
      (fun h => by cases enc.injective h)
      (fun h => by cases enc.injective h)
      (fun h => by cases enc.injective h)
      (hLP.2 _ (triple_forbidden (.lr i p j hi hj)))
    change (N : ℤ) ≤ m (enc (left i)) + m (enc (right j)) + m (enc (pivot p))
    omega
  have lh (p : Fin (k+1)) (j : Fin k) (hj : A.intoHinge p j) :
      (N : ℤ) ≤ L p + M (hinge j) + M (pivot p) := by
    apply least_one (hm _) (hm _)
    intro i hi
    have h := scaled_triple hN he
      (fun h => by cases enc.injective h)
      (fun h => by cases enc.injective h)
      (fun h => by cases enc.injective h)
      (hLP.2 _ (triple_forbidden (.lh i p j hi hj)))
    change (N : ℤ) ≤ m (enc (left i)) + m (enc (hinge j)) + m (enc (pivot p))
    omega
  have hr (j : Fin k) (p : Fin (k+1)) (hj : A.outOfHinge j p) :
      (N : ℤ) ≤ M (hinge j) + R p + M (pivot p) := by
    have h' : (N : ℤ) ≤ R p + M (hinge j) + M (pivot p) := by
      apply least_one (hm _) (hm _)
      intro i hi
      have h := scaled_triple hN he
        (fun h => by cases enc.injective h)
        (fun h => by cases enc.injective h)
        (fun h => by cases enc.injective h)
        (hLP.2 _ (triple_forbidden (.hr j p i hj hi)))
      change (N : ℤ) ≤ m (enc (right i)) + m (enc (hinge j)) + m (enc (pivot p))
      omega
    omega
  let del : ChainCore l k r → Finset (Fin 3 × Fin N)
    | .inl i => leftDel N (M (left i))
    | .inr (.inl p) => actualPivot A M p
    | .inr (.inr (.inl h)) => hingeDel N (M (hinge h))
    | .inr (.inr (.inr i)) => rightDel N (M (right i))
  have cap (v : ChainCore l k r) : ((del v).card : ℤ) ≤ 4 * M v := by
    rcases v with i | p | j | i
    · exact cap_left (hm _)
    · have hl : 0 ≤ L p := least_nonneg hn (fun _ => hm _)
      have hy : 0 ≤ R p := least_nonneg hn (fun _ => hm _)
      have hp : 0 ≤ M (pivot p) := hm _
      have h := lr p
      have h' := cap_pivot N (N-2*L p) (N-2*R p) (2*M (pivot p))
        (by omega) (by omega) (by omega) (by omega)
      have hs := actual_subset (N := N) (L := L p) (R := R p)
        (fun _ hi => least_le hi) (fun _ hi => least_le hi) (lh p) (fun j => hr j p)
      have hc : ((actualPivot (N := N) A M p).card : ℤ) ≤
          (pivotDel N (N-2*L p) (N-2*R p) (2*M (pivot p))).card := by
        exact_mod_cast Finset.card_le_card hs
      change ((actualPivot (N := N) A M p).card : ℤ) ≤ 4*M (pivot p)
      omega
    · exact cap_hinge (hm _)
    · exact cap_right (hm _)
  let e : Fin 3 × Fin N ≃ Fin (3*N) := finProdFinEquiv
  let D (j : Fin (3*N)) := Finset.univ.filter (fun i => e.symm j ∈ del (enc.symm i))
  have slot_mem (v : ChainCore l k r) (j : Fin (3*N)) :
      enc v ∈ D j ↔ e.symm j ∈ del v := by simp [D]
  have hden : 0 < (3 * N : ℚ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hN)
  refine ⟨3*N,D,fun _ => 1/(3*N : ℚ),fun _ => div_nonneg (by norm_num) hden.le,?_,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
      Nat.cast_ofNat]
    exact mul_one_div_cancel (ne_of_gt hden)
  · intro j
    apply triples_cut
    intro T hT
    by_contra hn'
    have survives (i : Fin n) (hi : i ∈ T) : i ∉ D j := fun h => hn' ⟨i,hi,h⟩
    cases hT with
    | lr i p y hi hy =>
      have hx := fun (hd : e.symm j ∈ leftDel N (M (left i))) =>
        survives (enc (left i)) (by simp) ((slot_mem (left i) j).mpr hd)
      have hy' := fun (hd : e.symm j ∈ rightDel N (M (right y))) =>
        survives (enc (right y)) (by simp) ((slot_mem (right y) j).mpr hd)
      have hp : e.symm j ∈ actualPivot A M p :=
        mem_actualPivot.mpr (.inl ⟨i,y,hi,hy,hx,hy'⟩)
      exact survives (enc (pivot p)) (by simp) ((slot_mem _ j).mpr hp)
    | lh i p h hi hh =>
      have hx := fun (hd : e.symm j ∈ leftDel N (M (left i))) =>
        survives (enc (left i)) (by simp) ((slot_mem (left i) j).mpr hd)
      have hy := fun (hd : e.symm j ∈ hingeDel N (M (hinge h))) =>
        survives (enc (hinge h)) (by simp) ((slot_mem (hinge h) j).mpr hd)
      have hp : e.symm j ∈ actualPivot A M p :=
        mem_actualPivot.mpr (.inr (.inl ⟨i,h,hi,hh,hx,hy⟩))
      exact survives (enc (pivot p)) (by simp) ((slot_mem _ j).mpr hp)
    | hr h p i hh hi =>
      have hx := fun (hd : e.symm j ∈ hingeDel N (M (hinge h))) =>
        survives (enc (hinge h)) (by simp) ((slot_mem (hinge h) j).mpr hd)
      have hy := fun (hd : e.symm j ∈ rightDel N (M (right i))) =>
        survives (enc (right i)) (by simp) ((slot_mem (right i) j).mpr hd)
      have hp : e.symm j ∈ actualPivot A M p :=
        mem_actualPivot.mpr (.inr (.inr ⟨h,i,hh,hi,hx,hy⟩))
      exact survives (enc (pivot p)) (by simp) ((slot_mem _ j).mpr hp)
  · intro i
    have eq : Finset.univ.filter (fun j => i ∈ D j) = (del (enc.symm i)).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,D,Finset.mem_map,Equiv.toEmbedding_apply]
      exact ⟨fun h => ⟨e.symm j,h,e.apply_symm_apply j⟩,fun ⟨a,ha,h⟩ => by
        rwa [← h,e.symm_apply_apply]⟩
    rw [eq,Finset.sum_const,Finset.card_map,nsmul_eq_mul,he i]
    have hcap := cap (enc.symm i)
    simp only [M,Equiv.apply_symm_apply] at hcap
    have hrat : ((del (enc.symm i)).card : ℚ) ≤ 4 * (m i : ℚ) := by exact_mod_cast hcap
    rw [← div_eq_mul_one_div, div_mul_div_comm]
    apply (div_le_div_iff_of_pos_right hden).2
    exact hrat

theorem typed_product_law : TypedProductLaw := by
  intro l k r n A enc
  refine ⟨?_,?_,order_free_rounding l k r n A enc⟩
  · intro D
    exact ⟨fun hr S ht => requests_hit_support.mp hr S (triple_forbidden ht), triples_cut D⟩
  · intro x
    refine ⟨fun hx => ⟨hx.1, fun S ht => hx.2 S (triple_forbidden ht)⟩,?_⟩
    rintro ⟨hn,hh⟩
    refine ⟨hn,fun S hs => ?_⟩
    obtain ⟨T,ht,hsub⟩ := forbidden_contains_triple hs
    exact (hh T ht).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hn i))

#print axioms typed_product_law

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
