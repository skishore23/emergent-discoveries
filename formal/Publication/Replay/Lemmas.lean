module

public import Publication.ReplaySpec
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ReplaySpec

open scoped BigOperators
open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Law.clipped {n m : ℕ} (l : Law K n m) : K :=
  ∑ i, min 1 ((n : K)*l.joint i i)

def balancedCost (q r m : ℕ) (root : K) : K :=
  ((m-r : ℕ) : K)*(q : K)^2 + (r : K)*((q : K)+1)^2 + 2*(q : K)*root + root^2

theorem Law.joint_nonnegative {n m : ℕ} (l : Law K n m) (i j : Fin n) :
    0 ≤ l.joint i j :=
  sum_nonneg fun s _ => mul_nonneg (mul_nonneg (l.wn s) (l.an s i)) (l.bn s j)

theorem Law.joint_total {n m : ℕ} (l : Law K n m) :
    ∑ i, ∑ j, l.joint i j = 1 := by
  have row (i : Fin n) : ∑ j, l.joint i j = ∑ s, l.w s*l.a s i := by
    unfold Law.joint
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← mul_sum, l.btotal, mul_one]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [← mul_sum, l.atotal, mul_one]
  exact l.wt

theorem Law.tv_eq_overlap {n m : ℕ} (l : Law K n m) (hn : n ≠ 0) :
    l.tv = 1 - (∑ i, min (1/(n : K)) (l.joint i i)) := by
  classical
  have nc : (n : K) ≠ 0 := by exact_mod_cast hn
  have nt : (0 : K) ≤ 1/(n : K) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have dsum : (∑ i : Fin n, ∑ j : Fin n, (diagonal i j : K)) = 1 := by
    simp [diagonal, nc, div_eq_mul_inv]
  have localId (i j : Fin n) :
      |l.joint i j - diagonal i j| =
        l.joint i j + diagonal i j - 2 * (if i = j then min (1/(n : K)) (l.joint i i) else 0) := by
    by_cases e : i = j
    · subst j
      simp only [diagonal, eq_self, ite_true]
      rcases le_total (l.joint i i) (1/(n : K)) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left h]; ring
    · simp [diagonal, e, abs_of_nonneg (l.joint_nonnegative i j)]
  unfold Law.tv
  simp_rw [localId, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [l.joint_total, dsum]
  have inlineSum (i : Fin n) :
      (∑ j : Fin n, if i = j then min (1/(n : K)) (l.joint i i) else 0) =
        min (1/(n : K)) (l.joint i i) := by simp
  simp_rw [inlineSum]
  ring

/-- A clipped atom can be distributed proportionally across its components. -/
theorem split_clipped {ι : Type*} [Fintype ι] (f : ι → K) (h : ∀ i, 0 ≤ f i) :
    ∃ u : ι → K, (∑ i, u i) = min 1 (∑ i, f i) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ f i ∧ u i ≤ 1) := by
  classical
  let mass := ∑ i, f i
  have hm : 0 ≤ mass := sum_nonneg (fun i _ => h i)
  by_cases hz : mass = 0
  · refine ⟨fun _ => 0, ?_, fun i => ⟨le_rfl, h i, zero_le_one⟩⟩
    change (∑ _ : ι, (0 : K)) = min 1 mass
    simp [hz]
  · have hp : 0 < mass := lt_of_le_of_ne hm (Ne.symm hz)
    let c := min 1 mass / mass
    have hc : 0 ≤ c := div_nonneg (le_min zero_le_one hm) hm
    have hc1 : c ≤ 1 := (div_le_iff₀ hp).mpr (by simp)
    have he : (∑ i, c*f i) = min 1 mass := by
      rw [← mul_sum]
      change min 1 mass / mass * mass = min 1 mass
      exact div_mul_cancel₀ _ hz
    refine ⟨fun i => c*f i, he, fun i => ⟨mul_nonneg hc (h i), ?_, ?_⟩⟩
    · simpa using mul_le_mul_of_nonneg_right hc1 (h i)
    · calc
        c * f i ≤ ∑ j, c*f j :=
          single_le_sum (fun j _ => mul_nonneg hc (h j)) (mem_univ i)
        _ = _ := he
        _ ≤ _ := min_le_left _ _

/-- A root-witness version of the normalized budget, with no sqrt dependency. -/
theorem Law.cut_budget {n m : ℕ} (l : Law K n m)
    (v : Fin m → Fin n → K) (root : Fin m → K)
    (vn : ∀ s i, 0 ≤ v s i) (rn : ∀ s, 0 ≤ root s)
    (rsq : ∀ s, root s ^ 2 = (n : K) * l.w s)
    (fits : ∀ s i, v s i ^ 2 ≤ (n : K) * l.w s * l.a s i * l.b s i) :
    (∑ s, (∑ i, v s i)^2) ≤ (n : K) := by
  have term (s : Fin m) (i : Fin n) :
      v s i ≤ root s*((l.a s i+l.b s i)/2) := by
    have h : l.a s i*l.b s i ≤ ((l.a s i+l.b s i)/2)^2 :=
      by nlinarith [sq_nonneg (l.a s i-l.b s i)]
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (root s))
    have hfit := fits s i
    rw [rsq s] at h'
    have nonn : 0 ≤ root s*((l.a s i+l.b s i)/2) :=
      mul_nonneg (rn s) (by linarith [l.an s i, l.bn s i])
    apply (mul_self_le_mul_self_iff (vn s i) nonn).mpr
    nlinarith only [h',hfit,rsq s]
  have row (s : Fin m) : (∑ i, v s i) ≤ root s := by
    calc
      _ ≤ ∑ i, root s*((l.a s i+l.b s i)/2) := sum_le_sum (fun i _ => term s i)
      _ = _ := by
        rw [← mul_sum]
        simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, l.atotal, l.btotal]
        ring
  calc
    _ ≤ ∑ s, root s^2 := sum_le_sum fun s _ => by
      have h := (mul_self_le_mul_self_iff (sum_nonneg (fun i _ => vn s i)) (rn s)).mp (row s)
      simpa only [pow_two] using h
    _ = _ := by simp_rw [rsq, ← mul_sum, l.wt, mul_one]

/-- Balancing exchange when the smaller component carries the fractional root. -/
theorem balance_one_unit (a b root : K) (gap : a+2 ≤ b) (h : root ≤ 1) :
    (a+1+root)^2 + (b-1)^2 ≤ (a+root)^2+b^2 := by
  nlinarith

/-- Moving the fractional root to a smaller component never increases cost. -/
theorem move_fraction (a b root : K) (hab : a ≤ b) (hr : 0 ≤ root) :
    (a+root)^2 + b^2 ≤ a^2 + (b+root)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hr]

end ReplaySpec
