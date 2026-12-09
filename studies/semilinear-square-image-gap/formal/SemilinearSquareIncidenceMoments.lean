import SemilinearSquareVariance
import SemilinearSquareCollisions

open Finset

namespace SemilinearSquare

variable {K H : Type*} [Fintype K] [DecidableEq K]

def incidence (g : H → K → K) (U : Finset H) (xy : K × K) : ℕ :=
  (U.filter (fun h => g h xy.1 = xy.2)).card

def agreement (g : H → K → K) (h k : H) : ℕ :=
  (univ.filter fun x : K => g h x = g k x).card

private theorem card_filter_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 :=
  (Finset.sum_boole (R := ℕ) p s).symm

theorem incidence_mass (g : H → K → K) (U : Finset H) :
    ∑ xy : K × K, incidence g U xy = Fintype.card K * U.card := by
  unfold incidence
  rw [Fintype.sum_prod_type]
  simp_rw [card_filter_sum]
  simp_rw [Finset.sum_comm (s := (univ : Finset K)) (t := U)]
  simp [mul_comm]

theorem incidence_agreement (g : H → K → K) (U V : Finset H) :
    ∑ xy : K × K, incidence g U xy * incidence g V xy =
      ∑ h ∈ U, ∑ k ∈ V, agreement g h k := by
  classical
  unfold incidence agreement
  rw [Fintype.sum_prod_type]
  simp_rw [card_filter_sum]
  simp_rw [sum_mul, mul_sum]
  simp_rw [Finset.sum_comm (s := (univ : Finset K)) (t := U),
    Finset.sum_comm (s := (univ : Finset K)) (t := V)]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x _
  by_cases he : g h x = g k x
  · simp [he]
  · have hz (y : K) : (if g h x = y then 1 else 0) * (if g k x = y then 1 else 0) = (0 : ℕ) := by
      by_cases hy : g h x = y
      · have hk : g k x ≠ y := fun hk => he (hy.trans hk.symm)
        simp [hy, hk]
      · simp [hy]
    simp [hz, he]

theorem incidence_second_moment (g : H → K → K) (U : Finset H)
    (hU : ∀ h ∈ U, ∀ k ∈ U, h ≠ k → agreement g h k ≤ 1) :
    ∑ xy : K × K, incidence g U xy ^ 2 ≤
      U.card ^ 2 + (Fintype.card K - 1) * U.card := by
  classical
  have hK : 0 < Fintype.card K ∨ Fintype.card K = 0 := by omega
  rcases hK with hK | hK
  · simp_rw [pow_two, incidence_agreement]
    have hbound (h : H) (hh : h ∈ U) :
        ∑ k ∈ U, agreement g h k ≤ U.card + (Fintype.card K - 1) := by
      rw [← sum_erase_add _ _ hh]
      have hdiag : agreement g h h = Fintype.card K := by simp [agreement]
      rw [hdiag]
      have hle : (∑ k ∈ U.erase h, agreement g h k) ≤ (U.erase h).card := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun k hk => hU h hh k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm
      rw [card_erase_of_mem hh] at hle
      have hpos := card_pos.mpr ⟨h, hh⟩
      omega
    calc
      _ ≤ ∑ h ∈ U, (U.card + (Fintype.card K - 1)) := sum_le_sum hbound
      _ = _ := by simp [mul_add, mul_comm]
  · have : IsEmpty K := Fintype.card_eq_zero_iff.mp hK
    simp


theorem cross_agreement_lower (g : H → K → K) (U V : Finset H)
    (hq : 1 ≤ Fintype.card K)
    (hU : ∀ h ∈ U, ∀ k ∈ U, h ≠ k → agreement g h k ≤ 1)
    (hV : ∀ h ∈ V, ∀ k ∈ V, h ≠ k → agreement g h k ≤ 1) :
    (U.card : ℝ) * V.card -
      ((Fintype.card K : ℝ) - 1) * Real.sqrt ((U.card : ℝ) * V.card) ≤
      ∑ h ∈ U, ∑ k ∈ V, (agreement g h k : ℝ) := by
  let q := Fintype.card K
  have hcard : (Fintype.card (K × K) : ℝ) = (q : ℝ) ^ 2 := by simp [q, pow_two]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hm (W : Finset H) :
      ∑ xy : K × K, (incidence g W xy : ℝ) = (q : ℝ) * W.card := by
    exact_mod_cast incidence_mass g W
  have hs (W : Finset H) (hW : ∀ h ∈ W, ∀ k ∈ W, h ≠ k → agreement g h k ≤ 1) :
      ∑ xy : K × K, (incidence g W xy : ℝ) ^ 2 ≤
        (W.card : ℝ) ^ 2 + ((q : ℝ) - 1) * W.card := by
    exact_mod_cast incidence_second_moment g W hW
  have h := agreement_lower_of_incidence_moments hq' (by positivity : (0 : ℝ) ≤ U.card)
    (by positivity : (0 : ℝ) ≤ V.card) hcard (fun xy => incidence g U xy) (fun xy => incidence g V xy)
    (hm U) (hm V) (hs U hU) (hs V hV)
  have he : (∑ xy : K × K, (incidence g U xy : ℝ) * incidence g V xy) =
      ∑ h ∈ U, ∑ k ∈ V, (agreement g h k : ℝ) := by
    exact_mod_cast incidence_agreement g U V
  rwa [he] at h


/-- Cross agreements on two different points inject into ordered incidence collisions. -/
theorem cross_agreement_pairs_le {K : Type*} [Fintype K] [DecidableEq K]
    (T U V : Finset (K ≃ K)) (hU : U ⊆ T) (hV : V ⊆ T) (hUV : Disjoint U V) :
    (∑ h ∈ U, ∑ k ∈ V,
      agreement (fun (w : K ≃ K) x => w x) h k *
        (agreement (fun (w : K ≃ K) x => w x) h k - 1)) ≤
      (orderedCollisions (T ×ˢ (univ : Finset (Distinct K))) relativeOutput).card := by
  let A (hk : (K ≃ K) × (K ≃ K)) := univ.filter (fun x : K => hk.1 x = hk.2 x)
  let S := (U ×ˢ V).sigma fun hk => (A hk).offDiag
  let C := orderedCollisions (T ×ˢ (univ : Finset (Distinct K))) relativeOutput
  have hcard : S.card =
      ∑ h ∈ U, ∑ k ∈ V, agreement (fun (w : K ≃ K) x => w x) h k *
        (agreement (fun (w : K ≃ K) x => w x) h k - 1) := by
    rw [show S = (U ×ˢ V).sigma (fun hk => (A hk).offDiag) from rfl, card_sigma, sum_product]
    simp_rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rfl
  let emb (p : ↥S) : ↥C := by
    obtain ⟨hh, hn⟩ := mem_sigma.mp p.2
    have hhk := mem_product.mp hh
    have hxy := mem_offDiag.mp hn
    let xy : Distinct K := ⟨p.1.2, hxy.2.2⟩
    refine ⟨((p.1.1.1, xy), (p.1.1.2, xy)), ?_⟩
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_product.mpr ⟨hU hhk.1, mem_univ _⟩,
      mem_product.mpr ⟨hV hhk.2, mem_univ _⟩, ?_⟩, ?_⟩
    · intro he
      exact disjoint_left.mp hUV hhk.1 (congrArg Prod.fst he ▸ hhk.2)
    · exact Prod.ext rfl (Prod.ext (mem_filter.mp hxy.1).2 (mem_filter.mp hxy.2.1).2)
  have hi : Function.Injective emb := by
    intro p z he
    apply Subtype.ext
    have h := congrArg Subtype.val he
    exact Sigma.ext (Prod.ext (congrArg (fun a => a.1.1) h) (congrArg (fun a => a.2.1) h))
      (heq_of_eq (congrArg (fun a => a.1.2.1) h))
  rw [← hcard]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective emb hi

end SemilinearSquare
