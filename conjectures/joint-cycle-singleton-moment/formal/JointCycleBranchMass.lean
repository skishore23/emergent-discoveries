import JointCycleBranches

open Finset

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] {t : ℕ} [Fact t.Prime]

abbrev BranchInput {l : ℕ} (G : Fin l → Prop) :=
  {p : Assignment (Alphabet K) l // ∀ i, Good t (p.1 i) ↔ G i}

theorem cardinal_goodRows [CharP K t] (hK : Fintype.card K = t ^ 3) :
    Nat.card {a : Alphabet K // Good t a} = (t ^ 3 - 1) - (t ^ 3 - 1) / (t - 1) := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun a : Alphabet K => Good t a))
  rw [Nat.card_sum, card_alphabet, card_badRows hK, hK] at h
  exact Nat.eq_sub_of_add_eq h

/-- Exact number of original assignments in one prescribed good/bad branch. -/
theorem branchInput_card [CharP K t] {l : ℕ} (G : Fin l → Prop) [DecidablePred G]
    (hK : Fintype.card K = t ^ 3) :
    let N := t ^ 3 - 1
    let B := N / (t - 1)
    let b := ((univ : Finset (Fin l)).filter fun i => ¬ G i).card
    Nat.card (BranchInput (K := K) (t := t) G) = (N - B) ^ (l - b) * B ^ b * N ^ l := by
  classical
  dsimp only
  let e : BranchInput (K := K) (t := t) G ≃
      (∀ i, {a : Alphabet K // Good t a ↔ G i}) × (Fin l → Alphabet K) :=
    { toFun := fun p => (fun i => ⟨p.val.1 i, p.property i⟩, p.val.2)
      invFun := fun p => ⟨(fun i => (p.1 i).val, p.2), fun i => (p.1 i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  simp_rw [Nat.card_pi, card_alphabet, hK]
  have fac (i : Fin l) : Nat.card {a : Alphabet K // Good t a ↔ G i} =
      if G i then (t ^ 3 - 1) - (t ^ 3 - 1) / (t - 1) else (t ^ 3 - 1) / (t - 1) := by
    by_cases hi : G i
    · rw [ite_eq_left hi, ← cardinal_goodRows hK]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [hi])
    · rw [ite_eq_right hi, ← card_badRows hK]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [hi])
  simp_rw [fac]
  rw [prod_ite]
  simp only [prod_const, card_univ, Fintype.card_fin]
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin l))) (p := G)
  rw [card_univ, Fintype.card_fin] at he
  rw [Nat.eq_sub_of_add_eq he]

end JointCycle
