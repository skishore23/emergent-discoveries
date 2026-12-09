import CycleCollisionSpec
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace CycleCollision

theorem next_castSucc (i : Fin l) : next i.castSucc = i.succ := by
  apply Fin.ext
  change (i.val + 1) % (l + 1) = i.val + 1
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

theorem next_last (l : ℕ) : next (Fin.last l) = 0 := by
  apply Fin.ext
  simp [next]

variable {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]

/-- A sum of products over all indexed left and right labels. -/
def cycleWeight (A : Matrix α β R) (l : ℕ) : R :=
  ∑ x : Fin l → α, ∑ y : Fin l → β, ∏ i, A (x i) (y i) * A (x (next i)) (y i)

private theorem sum_cons {k : ℕ} (g : (Fin (k + 1) → α) → R) :
    ∑ x, g x = ∑ a : α, ∑ x : Fin k → α, g (Fin.cons (α := fun _ => α) a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => α)) g).symm

private theorem pow_succ_entry [DecidableEq α] (G : Matrix α α R) (k : ℕ) (a b : α) :
    (G ^ (k + 1)) a b =
      ∑ x : Fin k → α, ∏ i : Fin (k + 1),
        G (Fin.cons (α := fun _ => α) a (Fin.snoc (α := fun _ => α) x b) i.castSucc) (Fin.cons (α := fun _ => α) a (Fin.snoc (α := fun _ => α) x b) i.succ) := by
  induction k generalizing a with
  | zero => simp [Fin.snoc, Fin.cons]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]

theorem cycleWeight_trace [DecidableEq α] (A : Matrix α β R) (l : ℕ) :
    cycleWeight A (l + 1) = trace ((A * Aᵀ) ^ (l + 1)) := by
  classical
  rw [show cycleWeight A (l + 1) =
      ∑ x : Fin (l + 1) → α, ∏ i, (A * Aᵀ) (x i) (x (next i)) by
    unfold cycleWeight
    apply Finset.sum_congr rfl
    intro x _
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact (Fintype.prod_sum (fun i j => A (x i) j * A (x (next i)) j)).symm]
  rw [Matrix.trace, sum_cons]
  simp_rw [Matrix.diag_apply, pow_succ_entry]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [next_last, Fin.succ_last, Fin.snoc_last, Fin.cons_zero]
  · rw [next_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]

end CycleCollision
