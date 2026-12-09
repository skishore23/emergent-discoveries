import SparseInverseRules

open scoped BigOperators

namespace SparseInverse
namespace LocalRules

variable {n m : ℕ}

noncomputable def degree (A : LocalRules n m) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun i => j ∈ A.support i)).card

noncomputable def hubs (A : LocalRules n m) (d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => d < A.degree j)

theorem sum_degree (A : LocalRules n m) :
    ∑ j : Fin m, A.degree j = ∑ i : Fin n, (A.support i).card := by
  classical
  have hh (i : Fin n) : Finset.univ.filter (fun j => j ∈ A.support i) = A.support i := by
    ext j
    simp
  have hd (j : Fin m) : A.degree j = ∑ i : Fin n, if j ∈ A.support i then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [hd]
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole, hh]
  rfl

theorem hubs_card_cost (A : LocalRules n m) (d K : ℕ) (hK : ∀ i, (A.support i).card ≤ K) :
    d * (A.hubs d).card ≤ K*n := by
  classical
  calc
    _ = ∑ _ ∈ A.hubs d, d := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ A.hubs d, A.degree j := Finset.sum_le_sum (fun j hj =>
      (Finset.mem_filter.mp hj).2.le)
    _ ≤ ∑ j : Fin m, A.degree j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ i : Fin n, (A.support i).card := sum_degree A
    _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum (fun i _ => hK i)
    _ = _ := by simp [Nat.mul_comm]

theorem project_degree {D : Finset (Word n)} {b : Domain D → Word m}
    {H : Finset (Fin m)} (S : HubSlice D b H) (A : LocalRules n m) (j : Fin (m-H.card)) :
    (A.project S).degree j = A.degree (S.kept j).val := by
  unfold degree
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_projectedSupport S A i j

theorem project_hubs_degree_le {D : Finset (Word n)} {b : Domain D → Word m}
    (A : LocalRules n m) (d : ℕ) (S : HubSlice D b (A.hubs d)) (j : Fin (m-(A.hubs d).card)) :
    (A.project S).degree j ≤ d := by
  rw [project_degree]
  by_contra! h
  exact (S.kept j).property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem exists_bounded_hub_slice {D : Finset (Word n)} {b : Domain D → Word m}
    {offset : Domain D → Fin m → ℝ} (A : LocalRules n m) (d K : ℕ)
    (hK : ∀ i, (A.support i).card ≤ K) (hdec : A.Decodes b)
    (hb : Function.Injective b) (hp : Preserves b offset) :
    ∃ S : HubSlice D b (A.hubs d),
      d * (A.hubs d).card ≤ K*n ∧
      Function.Injective S.projectedBin ∧ Preserves S.projectedBin (S.projectedOffset offset) ∧
      (A.project S).Decodes S.projectedBin ∧
      (∀ i, ((A.project S).support i).card ≤ K) ∧
      ∀ j, (A.project S).degree j ≤ d := by
  obtain ⟨S⟩ := exists_hubSlice (D := D) (b := b) (A.hubs d)
  exact ⟨S, A.hubs_card_cost d K hK, S.projected_injective hb, S.projected_preserves hp,
    A.project_decodes S hdec, fun i => (A.project_support_card S i).trans (hK i),
    A.project_hubs_degree_le d S⟩

end LocalRules
end SparseInverse
