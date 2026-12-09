import Publication.StructuralRounding.Source.Methods26CollapseRecognitionStatement
import Publication.StructuralRounding.Source.Methods25Reduction
import Mathlib.Tactic.NormNum

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open scoped BigOperators
open AdaptiveOwners (restrictAction repair_restrict keep_restrict)

variable {N d : ℕ} {w : Fin N → Word d} {q : Word d} {s t : Fin N}

theorem collapse_price : CollapseFailure w q s t ↔ PositivePriceFailure w q s t := by
  classical
  constructor
  · rintro ⟨S,hs,ht,⟨P,hP⟩,f,hf,hkeep⟩
    let D := Finset.univ \ S
    let ε : ℚ := 1 / (↑N + 1)
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg _
    have hn1 : (0 : ℚ) < ↑N + 1 := add_pos_of_nonneg_of_pos hN (by decide)
    have hε : 0 < ε := one_div_pos.mpr hn1
    let p (x : Fin N) : ℚ := if x ∈ S then 1 else ε
    have hp (x) : 0 < p x := by by_cases hx : x ∈ S <;> simp [p,hx,hε]
    refine ⟨p,D,restrictAction S f,hp,by simp [D,hs],by simp [D,ht],repair_restrict hf,?_,?_⟩
    · intro x
      by_cases hx : x ∈ S
      · obtain ⟨a,ha⟩ := hkeep x hx
        simp [restrictAction,hx,D,ha]
      · simp [restrictAction,hx,D]
    · intro C _ _ hC
      have hit : ∃ i, P.vertex i ∈ C := by
        by_contra hn
        exact hC ⟨P,fun i => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,fun hi => hn ⟨i,hi⟩⟩⟩
      obtain ⟨i,hi⟩ := hit
      have lower : (1 : ℚ) ≤ discardPrice p C := by
        have hsingle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.singleton_subset_iff.mpr hi) (fun x _ _ => (hp x).le)
        simpa [discardPrice,p,hP i] using hsingle
      have upper : discardPrice p D < 1 := by
        have he : discardPrice p D = (D.card : ℚ) * ε := by
          unfold discardPrice
          rw [Finset.sum_congr rfl (g := fun _ => ε)]
          · simp
          · intro x hx
            simp [p,(Finset.mem_sdiff.mp hx).2]
        have hcard : D.card ≤ N := by
          simpa using Finset.card_le_univ D
        have hcard' : (D.card : ℚ) ≤ N := by exact_mod_cast hcard
        rw [he]
        calc
          (D.card : ℚ) * ε ≤ (N : ℚ) * ε := mul_le_mul_of_nonneg_right hcard' hε.le
          _ < 1 := by
            simp only [ε,mul_one_div]
            apply (div_lt_iff₀ hn1).mpr
            simp
      exact upper.trans_le lower
  · rintro ⟨p,D,f,_,hs,ht,hf,hexact,hprice⟩
    let S := Finset.univ \ D
    have conflict : PathConflict w s t S := by
      by_contra hn
      exact (lt_irrefl _) (hprice D hs ht hn)
    refine ⟨S,by simp [S,hs],by simp [S,ht],conflict,f,hf,?_⟩
    intro x hx
    have hn := (Finset.mem_sdiff.mp hx).2
    cases h : f x with
    | none => exact (hn ((hexact x).mp h)).elim
    | some a => exact ⟨a,rfl⟩

#print axioms collapse_price
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
