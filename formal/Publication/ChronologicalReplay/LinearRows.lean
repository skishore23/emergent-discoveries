module

public import Mathlib.Algebra.BigOperators.Fin

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Submodule Set

namespace ChronologicalReplay.LinearRows

theorem card_le_of_row_mixing {I K J : Type*} [Fintype I] [Fintype K]
    (observed : I → J → ℝ) (hidden : K → J → ℝ)
    (independent : LinearIndependent ℝ observed)
    (mix : ∀ i, ∃ c : K → ℝ, (∑ k, c k • hidden k) = observed i) :
    Fintype.card I ≤ Fintype.card K := by
  have subset : span ℝ (range observed) ≤ span ℝ (range hidden) :=
    span_le.mpr (range_subset_iff.mpr fun i => (mem_span_range_iff_exists_fun (R := ℝ)).mpr (mix i))
  let _ : FiniteDimensional ℝ (span ℝ (range hidden)) := Module.Finite.span_of_finite ℝ (finite_range hidden)
  rw [← finrank_span_eq_card independent]
  exact (Submodule.finrank_mono subset).trans (finrank_range_le_card (R := ℝ) hidden)

theorem hidden_in_observed_span {I K J : Type*} [Fintype I] [Fintype K]
    (observed : I → J → ℝ) (hidden : K → J → ℝ)
    (independent : LinearIndependent ℝ observed)
    (mix : ∀ i, ∃ c : K → ℝ, (∑ k, c k • hidden k) = observed i)
    (widths : Fintype.card I = Fintype.card K) (k : K) :
    ∃ c : I → ℝ, (∑ i, c i • observed i) = hidden k := by
  have subset : span ℝ (range observed) ≤ span ℝ (range hidden) :=
    span_le.mpr (range_subset_iff.mpr fun i => (mem_span_range_iff_exists_fun (R := ℝ)).mpr (mix i))
  let _ : FiniteDimensional ℝ (span ℝ (range hidden)) := Module.Finite.span_of_finite ℝ (finite_range hidden)
  have equal : span ℝ (range observed) = span ℝ (range hidden) := by
    apply Submodule.eq_of_le_of_finrank_le subset
    rw [finrank_span_eq_card independent, widths]
    exact finrank_range_le_card (R := ℝ) hidden
  apply (mem_span_range_iff_exists_fun (R := ℝ)).mp
  rw [equal]
  exact subset_span (mem_range_self k)

theorem three_anchor_rows {J : Type*}
    (f : Fin 3 → J → ℝ) (j0 j1 j2 : J) (a m : ℝ)
    (ha : a ≠ 0) (hm : m ≠ 0)
    (h0 : ∀ i, f i j0 = m * (if i = 2 then 1 + a else 1))
    (h1 : ∀ i, f i j1 = m * (if i = 2 then 1 - a else 1))
    (h2 : ∀ i, f i j2 = m * (if i = 0 then 2 else if i = 1 then 0 else 1)) :
    LinearIndependent ℝ f := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have eq0 := congrFun hc j0
  have eq1 := congrFun hc j1
  have eq2 := congrFun hc j2
  simp [Fin.sum_univ_three, h0] at eq0
  simp [Fin.sum_univ_three, h1] at eq1
  simp [Fin.sum_univ_three, h2] at eq2
  have e0 : m * (c 0 + c 1 + c 2 * (1 + a)) = 0 := by linarith only [eq0]
  have e1 : m * (c 0 + c 1 + c 2 * (1 - a)) = 0 := by linarith only [eq1]
  have e2 : m * (2 * c 0 + c 2) = 0 := by linarith only [eq2]
  replace e0 := (mul_eq_zero.mp e0).resolve_left hm
  replace e1 := (mul_eq_zero.mp e1).resolve_left hm
  replace e2 := (mul_eq_zero.mp e2).resolve_left hm
  have ac : a * c 2 = 0 := by linarith only [e0,e1]
  have c2 := (mul_eq_zero.mp ac).resolve_left ha
  have c0 : c 0 = 0 := by linarith only [e2,c2]
  have c1 : c 1 = 0 := by simpa [c0, c2] using e0
  intro i
  fin_cases i <;> assumption

#print axioms card_le_of_row_mixing
#print axioms hidden_in_observed_span
#print axioms three_anchor_rows
end ChronologicalReplay.LinearRows

open scoped BigOperators

namespace ChronologicalReplay.LinearRows

theorem normalized_coefficients {I J : Type*} [Fintype I] [Fintype J]
    (c : I → ℝ) (f : I → J → ℝ) (g : J → ℝ)
    (hn : ∀ i, ∑ j, f i j = 1) (hg : ∑ j, g j = 1)
    (he : ∀ j, ∑ i, c i * f i j = g j) : ∑ i, c i = 1 := by
  calc
    ∑ i, c i = ∑ i, c i * ∑ j, f i j := by simp [hn]
    _ = ∑ j, ∑ i, c i * f i j := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = 1 := by simpa only [he] using hg

theorem mix_affine {I : Type*} [Fintype I]
    (c x y : I → ℝ) (b u v : ℝ) (hn : ∑ i, c i = 1) :
    (∑ i, c i * (b + x i * u + y i * v)) =
      b + (∑ i, c i * x i) * u + (∑ i, c i * y i) * v := by
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hn, one_mul]

end ChronologicalReplay.LinearRows
