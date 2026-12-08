import Publication.NativeFiveHalves.Spec
import Publication.NativeFiveHalves.Cycle30NativeArcs

namespace Emergent.BoundedFanIn

open SumDeletionProof (inArc arc_conf arc_count)

private theorem arc_count_any {A B : ℕ} (h : B ≤ A) (x : Fin A)
    (d : ∀ t : Fin A, Decidable (inArc B t x)) :
    (∑ t : Fin A, @ite ℕ (inArc B t x) (d t) 1 0) = B := by
  calc
    _ = ∑ t : Fin A, @ite ℕ (inArc B t x)
        (SumDeletionProof.instDecidableInArc B t x) 1 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : inArc B t x <;> simp [ht]
    _ = _ := arc_count h x

theorem nativeWeightedOneFloorObstruction_proved : NativeWeightedOneFloorObstruction := by
  classical
  intro p q n hq hp hn X w C K
  let _ : Fintype X.Vertex := X.finite
  dsimp only
  intro hW hclique hround hmass A B hB hAB hle hstrict
  rintro ⟨f, hf⟩
  obtain ⟨j,hj⟩ := hstrict
  have hn' : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card hn' j
  let I := {i : Fin n // i ≠ k}
  let T := (i : I) → Fin (A i.val)
  let P (t : T) (u : X.Vertex) : Prop := ∀ i : I, inArc (B i.val) (t i) (f u i.val)
  let M (t : T) := ∑ u : X.Vertex, if P t u then w u else 0
  have hBA (i : Fin n) : B i ≤ A i := by have := hAB i; omega
  have hcap (t : T) : M t ≤ K := by
    have hcell (a : Fin (A k)) :
        (∑ u : X.Vertex, if P t u ∧ inArc (B k) a (f u k) then w u else 0) ≤ C := by
      rw [← Finset.sum_filter]
      apply hclique
      intro u hu v hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      by_contra hnuv
      apply hf u v hnuv
      intro i
      by_cases hi : i = k
      · subst i
        exact arc_conf (hB k) hu'.2 hv'.2
      · exact arc_conf (hB i) (hu'.1 ⟨i,hi⟩) (hv'.1 ⟨i,hi⟩)
    have hsum :
        (∑ a : Fin (A k), ∑ u : X.Vertex,
          if P t u ∧ inArc (B k) a (f u k) then w u else 0) = B k * M t := by
      rw [Finset.sum_comm]
      unfold M
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : P t u
      · simp only [hu, true_and, ite_true]
        simp_rw [show ∀ a : Fin (A k), (if inArc (B k) a (f u k) then w u else 0) =
            (if inArc (B k) a (f u k) then 1 else 0) * w u by intro a; split <;> simp]
        rw [← Finset.sum_mul]
        exact congrArg (fun a : ℕ => a * w u)
          (arc_count_any (hBA k) (f u k) (fun _ => Classical.propDecidable _))
      · simp [hu]
    have hh : B k * M t ≤ A k * C := by
      rw [← hsum]
      calc
        _ ≤ ∑ _ : Fin (A k), C := Finset.sum_le_sum fun a _ => hcell a
        _ = _ := by simp
    by_contra! hgt
    have hlow := Nat.mul_le_mul_left (q * B k) (show K+1 ≤ M t by omega)
    have hwide := Nat.mul_le_mul_left q hh
    have hratio := Nat.mul_le_mul_right C (hle k)
    have hhigh := Nat.mul_lt_mul_of_pos_right hround (hB k)
    nlinarith only [hlow, hwide, hratio, hhigh]
  have hind (t : T) (u : X.Vertex) :
      (if P t u then w u else 0) =
        (∏ i : I, if inArc (B i.val) (t i) (f u i.val) then 1 else 0) * w u := by
    by_cases h : P t u
    · have hprod : (∏ i : I, if inArc (B i.val) (t i) (f u i.val) then (1:ℕ) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => ite_eq_left (h i)
      simp [h,hprod]
    · have he : ∃ i : I, ¬ inArc (B i.val) (t i) (f u i.val) := not_forall.mp h
      obtain ⟨i,hi⟩ := he
      have hprod : (∏ i : I, if inArc (B i.val) (t i) (f u i.val) then (1:ℕ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp [h,hprod]
  have hsum : (∑ t : T, M t) = (∏ i : I, B i.val) * (∑ u : X.Vertex, w u) := by
    unfold M
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [hind, ← Finset.sum_mul]
    congr 1
    have hh := (Finset.prod_univ_sum (fun i : I => (Finset.univ : Finset (Fin (A i.val))))
      (fun i a => if inArc (B i.val) a (f u i.val) then (1 : ℕ) else 0)).symm
    rw [Fintype.piFinset_univ] at hh
    refine hh.trans (Finset.prod_congr rfl fun i _ => ?_)
    exact arc_count_any (hBA i.val) (f u i.val) (fun _ => Classical.propDecidable _)
  have hbound : (∏ i : I, B i.val) * (∑ u : X.Vertex, w u) ≤ (∏ i : I, A i.val) * K := by
    rw [← hsum]
    calc
      _ ≤ ∑ _ : T, K := Finset.sum_le_sum fun t _ => hcap t
      _ = _ := by simp [T,Fintype.card_pi]
  have hc : Fintype.card I = n-1 := by
    change Fintype.card {i : Fin n // ¬ i = k} = n-1
    rw [Fintype.card_subtype_compl]
    simp
  have hposA (i : Fin n) : 0 < A i := (hB i).trans_le (hBA i)
  have hprod : q^(n-1) * (∏ i : I, A i.val) < p^(n-1) * (∏ i : I, B i.val) := by
    have hh : (∏ i : I, q * A i.val) < ∏ i : I, p * B i.val :=
      Finset.prod_lt_prod₀ (fun i _ => Nat.mul_pos hq (hposA i.val))
        (fun i _ => hle i.val) ⟨⟨j,Ne.symm hk⟩,Finset.mem_univ _,hj⟩
    simpa [Finset.prod_mul_distrib,hc] using hh
  have hK : 0 < K := by
    by_contra! hh
    have hz : K = 0 := by omega
    have hh' := Nat.mul_pos (pow_pos hq (n-1)) hW
    rw [hz, mul_zero] at hmass
    exact hh'.ne' hmass
  have h1 := Nat.mul_le_mul_left (q^(n-1)) hbound
  have h2 := Nat.mul_lt_mul_of_pos_right hprod hK
  have heq : q^(n-1) * ((∏ i : I, B i.val) * (∑ u : X.Vertex, w u)) =
      (p^(n-1) * (∏ i : I, B i.val)) * K := by
    calc
      _ = (∏ i : I, B i.val) * (q^(n-1) * (∑ u : X.Vertex, w u)) := by ac_rfl
      _ = _ := by rw [hmass]; ac_rfl
  rw [heq, ← Nat.mul_assoc] at h1
  exact (not_lt_of_ge h1) h2

#print axioms nativeWeightedOneFloorObstruction_proved

end Emergent.BoundedFanIn
