import JointCycleIdentity
import Mathlib.Algebra.Group.Fin.Basic

open Finset

namespace JointCycle

def nextEquiv (l : ℕ) : Fin (l + 1) ≃ Fin (l + 1) :=
  Equiv.addRight 1

theorem nextEquiv_apply (l : ℕ) (i : Fin (l + 1)) : nextEquiv l i = next i := by
  apply Fin.ext
  change (i.val + (1 % (l + 1))) % (l + 1) = (i.val + 1) % (l + 1)
  exact Nat.add_mod_mod _ _ _

def prev {l : ℕ} (i : Fin (l + 1)) : Fin (l + 1) := (nextEquiv l).symm i

@[simp] theorem next_prev {l : ℕ} (i : Fin (l + 1)) : next (prev i) = i := by
  rw [← nextEquiv_apply]
  exact (nextEquiv l).apply_symm_apply i

@[simp] theorem prev_next {l : ℕ} (i : Fin (l + 1)) : prev (next i) = i := by
  rw [← nextEquiv_apply]
  exact (nextEquiv l).symm_apply_apply i

theorem prev_succ {l : ℕ} (i : Fin l) : prev i.succ = i.castSucc := by
  have h : next i.castSucc = i.succ :=
    Fin.ext (next_of_lt i.castSucc (Nat.succ_lt_succ i.isLt))
  rw [← h, prev_next]

theorem prev_zero (l : ℕ) : prev (0 : Fin (l + 1)) = Fin.last l := by
  rw [← next_last l, prev_next]

variable {K : Type*} [Field K]

theorem weighted_cycle_sum {l : ℕ} (p w : Fin (l + 1) → K) :
    (∑ i, (p i - p (next i)) * w i) = ∑ i, (w i - w (prev i)) * p i := by
  have he := (nextEquiv l).sum_comp (fun j => p j * w (prev j))
  simp only [nextEquiv_apply, prev_next] at he
  simp only [sub_mul, sum_sub_distrib]
  rw [he]
  exact congrArg₂ (· - ·)
    (sum_congr rfl (fun _ _ => mul_comm ..))
    (sum_congr rfl (fun _ _ => mul_comm ..))

/-- The paper's single hyperplane equation in the free potential coordinates. -/
theorem weighted_cycle_equation {l : ℕ} (p w : Fin (l + 1) → K)
    (hp : p 0 = 1) :
    (∑ i, (p i - p (next i)) * w i) = 0 ↔
      (∑ i : Fin l, (w i.succ - w i.castSucc) * p i.succ) = w (Fin.last l) - w 0 := by
  rw [weighted_cycle_sum, Fin.sum_univ_succ, hp, mul_one, prev_zero]
  simp_rw [prev_succ]
  constructor <;> intro h <;> linear_combination h

theorem nonconstant_weight_has_coefficient {l : ℕ} (w : Fin (l + 1) → K)
    (h : ¬ ∀ i, w i = w 0) :
    ∃ i : Fin l, w i.succ - w i.castSucc ≠ 0 := by
  classical
  by_contra! hn
  apply h
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (sub_eq_zero.mp (hn j)).trans ih

theorem distinct_weights_two_coefficients {l : ℕ} (hl : 2 ≤ l) (w : Fin (l + 1) → K)
    (hw : Function.Injective w) :
    ∃ i j : Fin l, i ≠ j ∧ w i.succ - w i.castSucc ≠ 0 ∧
      w j.succ - w j.castSucc ≠ 0 := by
  let i : Fin l := ⟨0, by omega⟩
  let j : Fin l := ⟨1, by omega⟩
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  all_goals
    intro h
    have he := congrArg Fin.val (hw (sub_eq_zero.mp h))
    simp at he

end JointCycle
