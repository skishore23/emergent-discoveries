import JointCycleSpec
import Mathlib.Tactic

open Finset

namespace JointCycle

variable {K : Type*} [Field K]

theorem next_of_lt {l : ℕ} (i : Fin l) (hi : i.val + 1 < l) :
    (next i).val = i.val + 1 := Nat.mod_eq_of_lt hi

theorem next_last (l : ℕ) : next (Fin.last l) = 0 := by
  apply Fin.ext
  simp [next]

/-- Affine coefficients from composing the first n steps in their traversal order. -/
def prefixCoeffs (a b : ℕ → K) : ℕ → K × K
  | 0 => (1, 0)
  | n + 1 => (a n * (prefixCoeffs a b n).1, a n * (prefixCoeffs a b n).2 + b n)

def walk (a b : ℕ → K) (x : K) (n : ℕ) : K :=
  (prefixCoeffs a b n).1 * x + (prefixCoeffs a b n).2

@[simp] theorem walk_zero (a b : ℕ → K) (x : K) : walk a b x 0 = x := by
  simp [walk, prefixCoeffs]

theorem walk_succ (a b : ℕ → K) (x : K) (n : ℕ) :
    walk a b x (n + 1) = a n * walk a b x n + b n := by
  simp only [walk, prefixCoeffs]
  ring

theorem prefix_slope (a b : ℕ → K) (n : ℕ) :
    (prefixCoeffs a b n).1 = ∏ j ∈ range n, a j := by
  induction n with
  | zero => simp [prefixCoeffs]
  | succ n ih => rw [prefixCoeffs, prod_range_succ, ih, mul_comm]

theorem prefix_shift_eq_sum (a b : ℕ → K) (n : ℕ) :
    (prefixCoeffs a b n).2 =
      ∑ i ∈ range n, (∏ j ∈ range n with i < j, a j) * b i := by
  induction n with
  | zero => simp [prefixCoeffs]
  | succ n ih =>
    rw [prefixCoeffs, ih, sum_range_succ, mul_sum]
    have he (i : ℕ) (hi : i ∈ range n) :
        ((range (n + 1)).filter fun j => i < j) = insert n ((range n).filter fun j => i < j) := by
      ext j
      simp only [mem_filter, mem_range, mem_insert]
      have := mem_range.mp hi
      omega
    have hz : ((range (n + 1)).filter fun j => n < j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h := mem_filter.mp hj
      have := mem_range.mp h.1
      omega
    rw [hz, prod_empty, one_mul]
    apply congrArg (fun z => z + b n)
    apply sum_congr rfl
    intro i hi
    rw [he i hi, prod_insert (fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1))]
    ring

theorem walk_injective (a b : ℕ → K) (n : ℕ) (ha : ∀ i < n, a i ≠ 0) :
    Function.Injective (fun x => walk a b x n) := by
  intro x y h
  apply mul_left_cancel₀
    (show (prefixCoeffs a b n).1 ≠ 0 by
      rw [prefix_slope]
      exact prod_ne_zero_iff.mpr fun i hi => ha i (mem_range.mp hi))
  exact add_right_cancel h

/-- Extend a cyclic array to natural indices by periodic repetition. -/
def periodic {l : ℕ} (a : Fin (l + 1) → K) (j : ℕ) : K :=
  a ⟨j % (l + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

omit [Field K] in
@[simp] theorem periodic_val {l : ℕ} (a : Fin (l + 1) → K) (i : Fin (l + 1)) :
    periodic a i.val = a i := by simp [periodic, Nat.mod_eq_of_lt i.isLt]

def trajectory {l : ℕ} (a b : Fin (l + 1) → K) (x : K) (i : Fin (l + 1)) : K :=
  walk (periodic a) (periodic b) x i.val

theorem trajectory_unique {l : ℕ} (a b v : Fin (l + 1) → K)
    (hv : ∀ i, v (next i) = a i * v i + b i) :
    v = trajectory a b (v 0) := by
  funext i
  induction i using Fin.induction with
  | zero => simp [trajectory]
  | succ i ih =>
    have hi : next i.castSucc = i.succ :=
      Fin.ext (next_of_lt i.castSucc (Nat.succ_lt_succ i.isLt))
    have he := hv i.castSucc
    rw [hi, ih] at he
    unfold trajectory at *
    rw [Fin.val_succ, walk_succ]
    change v i.succ = periodic a i.castSucc.val * _ + periodic b i.castSucc.val
    rw [periodic_val, periodic_val]
    exact he

/-- Cyclic trajectories correspond exactly to fixed roots of the full affine return. -/
def trajectoryEquiv {l : ℕ} (a b : Fin (l + 1) → K) :
    {v : Fin (l + 1) → K // ∀ i, v (next i) = a i * v i + b i} ≃
      {x : K // walk (periodic a) (periodic b) x (l + 1) = x} where
  toFun v := ⟨v.1 0, by
    have he := v.2 (Fin.last l)
    rw [next_last] at he
    have h := congrFun (trajectory_unique a b v.1 v.2) (Fin.last l)
    rw [h] at he
    rw [walk_succ]
    change periodic a (Fin.last l).val * _ + periodic b (Fin.last l).val = _
    rw [periodic_val, periodic_val]
    exact he.symm⟩
  invFun x := ⟨trajectory a b x.1, fun i => by
    by_cases hi : i.val + 1 < l + 1
    · unfold trajectory
      rw [next_of_lt i hi, walk_succ, periodic_val, periodic_val]
    · have he : i = Fin.last l := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      rw [next_last]
      have hx := x.2
      rw [walk_succ] at hx
      change periodic a (Fin.last l).val * _ + periodic b (Fin.last l).val = _ at hx
      rw [periodic_val, periodic_val] at hx
      simpa [trajectory] using hx.symm⟩
  left_inv v := Subtype.ext (trajectory_unique a b v.1 v.2).symm
  right_inv x := Subtype.ext (by simp [trajectory])

theorem affine_fixed_unique {a b x y : K} (ha : a ≠ 1)
    (hx : a * x + b = x) (hy : a * y + b = y) : x = y := by
  have he : (a - 1) * (x - y) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha))

end JointCycle
