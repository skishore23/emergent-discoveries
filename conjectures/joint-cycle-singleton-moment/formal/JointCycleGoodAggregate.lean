import JointCyclePartition
import JointCycleBranchMass
import JointCycleGoodCount
import JointCycleParameterCount

open Finset
open scoped Classical

namespace JointCycle

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {t : ℕ} [Fact t.Prime]

def AllGood {l : ℕ} (p : Assignment (Alphabet K) l) : Prop := ∀ i, Good t (p.1 i)

noncomputable def goodFiber {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) : ℕ :=
  (partFiber (localTable t) (AllGood (t := t)) z).card

noncomputable def badFiber {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) : ℕ :=
  (partFiber (localTable t) (fun p => ¬ AllGood (t := t) p) z).card

noncomputable def identityOutputs (l : ℕ) : Finset (Fin (l + 1) → Alphabet K × Alphabet K) :=
  univ.filter (IdentityReturn (t := t))

theorem goodFiber_eq_branch {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) :
    goodFiber (t := t) z = Nat.card (Branch (t := t) (fun _ => True) z) := by
  unfold goodFiber
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨p.val, (mem_filter.mp (mem_filter.mp p.property).1).2,
        fun i => iff_true_intro ((mem_filter.mp p.property).2 i)⟩
      invFun := fun p => ⟨p.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, p.property.1⟩,
        fun i => (p.property.2 i).mpr trivial⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fact t.Prime] in
theorem identityOutputs_card (l : ℕ) :
    (identityOutputs (K := K) (t := t) l).card =
      Nat.card {z : Fin (l + 1) → Alphabet K × Alphabet K // IdentityReturn (t := t) z} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem good_input_mass [CharP K t] (hK : Fintype.card K = t ^ 3) (l : ℕ) :
    let N := t ^ 3 - 1
    let B := N / (t - 1)
    (univ.filter (AllGood (K := K) (t := t) (l := l))).card = (N - B) ^ l * N ^ l := by
  dsimp only
  have h := branchInput_card (t := t) (fun _ : Fin l => True) hK
  dsimp only at h
  have he : Nat.card (BranchInput (K := K) (t := t) (fun _ : Fin l => True)) =
      (univ.filter (AllGood (K := K) (t := t) (l := l))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simp [AllGood]
  rw [he] at h
  simpa using h

theorem bad_input_mass_add_good [CharP K t] (hK : Fintype.card K = t ^ 3) (l : ℕ) :
    let N := t ^ 3 - 1
    let B := N / (t - 1)
    (univ.filter (fun p => ¬ AllGood (K := K) (t := t) (l := l) p)).card +
      (N - B) ^ l * N ^ l = N ^ (2*l) := by
  dsimp only
  have he := card_filter_add_card_filter_not (s := univ) (p := AllGood (K := K) (t := t) (l := l))
  rw [good_input_mass hK, card_univ, ← Nat.card_eq_fintype_card, assignment_card, hK, add_comm] at he
  exact he

/-- Exact branch decomposition for the good excess over the good diagonal. -/
theorem good_squared_eq (l : ℕ) :
    (∑ z : Fin (l + 1) → Alphabet K × Alphabet K, goodFiber (t := t) z ^ 2) =
      (univ.filter (AllGood (K := K) (t := t) (l := l + 1))).card +
      ∑ z ∈ identityOutputs (K := K) (t := t) l, goodFiber (t := t) z * (goodFiber (t := t) z - 1) := by
  have he (z : Fin (l + 1) → Alphabet K × Alphabet K) :
      goodFiber (t := t) z ^ 2 = goodFiber (t := t) z +
        if IdentityReturn (t := t) z then goodFiber (t := t) z * (goodFiber (t := t) z - 1) else 0 := by
    by_cases hi : IdentityReturn (t := t) z
    · rw [ite_eq_left hi]
      generalize goodFiber (t := t) z = n
      cases n <;> simp [pow_two, Nat.mul_succ, mul_comm, add_comm]
    · rw [ite_eq_right hi, add_zero]
      have h := goodBranch_card_le_one_of_not_identity z hi
      rw [← goodFiber_eq_branch] at h
      generalize goodFiber (t := t) z = n at *
      interval_cases n <;> decide
  simp_rw [he]
  rw [sum_add_distrib, ← sum_filter]
  exact congrArg (· + _) (sum_partFiber_card (localTable (K := K) t) (AllGood (t := t) (l := l + 1)))

theorem good_excess_bounds [CharP K t] (hK : Fintype.card K = t ^ 3) (l : ℕ) :
    let Q := t ^ 3
    let B := (Q - 1) / (t - 1)
    let d := Q - (l + 1) * (1 + B)
    let I := (identityOutputs (K := K) (t := t) l).card
    let X := ∑ z ∈ identityOutputs (K := K) (t := t) l,
      goodFiber (t := t) z * (goodFiber (t := t) z - 1)
    I * (d * (d - 1)) ≤ X ∧ X ≤ I * Q ^ 2 := by
  dsimp only
  constructor
  · let d := t ^ 3 - (l + 1) * (1 + (t ^ 3 - 1) / (t - 1))
    change (identityOutputs (K := K) (t := t) l).card * (d * (d - 1)) ≤ _
    have hc : (∑ _ ∈ identityOutputs (K := K) (t := t) l, d * (d - 1)) =
        (identityOutputs (K := K) (t := t) l).card * (d * (d - 1)) := by simp
    rw [← hc]
    apply sum_le_sum
    intro z hz
    have he := field_le_goodBranch_card_add_error z (mem_filter.mp hz).2
    rw [← goodFiber_eq_branch, hK, card_badRows hK] at he
    have hd : t ^ 3 - (l + 1) * (1 + (t ^ 3 - 1) / (t - 1)) ≤ goodFiber (t := t) z := by omega
    exact Nat.mul_le_mul hd (Nat.sub_le_sub_right hd _)
  · refine le_trans (sum_le_sum (g := fun _ => (t ^ 3) ^ 2) ?_) (by simp)
    intro z _
    have he := goodBranch_card_le_field (t := t) z
    rw [← goodFiber_eq_branch, hK] at he
    rw [pow_two]
    exact Nat.mul_le_mul he ((Nat.sub_le ..).trans he)

theorem native_singleton_budget (l : ℕ) :
    singletonDeficit (localTable (K := K) t) (l + 1) ≤
      (identityOutputs (K := K) (t := t) l).card * Fintype.card K +
      2 * (univ.filter (fun p => ¬ AllGood (K := K) (t := t) (l := l + 1) p)).card := by
  have h := singleton_budget (localTable (K := K) t) (AllGood (t := t))
    (identityOutputs (t := t) l)
    (fun z hz => by
      have hi : ¬ IdentityReturn (t := t) z := fun hi => hz (mem_filter.mpr ⟨mem_univ _, hi⟩)
      exact (goodFiber_eq_branch z).trans_le (goodBranch_card_le_one_of_not_identity z hi))
  apply h.trans
  apply Nat.add_le_add_right
  refine le_trans (sum_le_sum (g := fun _ => Fintype.card K) ?_) (by simp)
  intro z _
  exact (goodFiber_eq_branch z).trans_le (goodBranch_card_le_field z)

end JointCycle
