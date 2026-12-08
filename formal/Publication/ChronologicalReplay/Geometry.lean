module

public import Mathlib.Algebra.BigOperators.Fin

public import Publication.ChronologicalReplaySpec
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Finset
namespace ChronologicalReplay

def inSquare (p : Point) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1

theorem normalized_read (p : Point) (h : inSquare p) :
    (∀ j, 0 ≤ read p j) ∧ (∑ j, read p j) = 1 := by
  rcases h with ⟨xl,xh,yl,yh⟩
  constructor
  · intro j
    fin_cases j <;> simp [read] <;> linarith
  · rw [Fin.sum_univ_four]
    simp [read]
    ring

/-- Exact saturation of an exposed upper supporting functional. -/
theorem exposed_saturation {I : Type*} [Fintype I]
    (w height : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, height i ≤ 1)
    (weight : ∑ i, w i = 1) (total : ∑ i, w i*height i = 1)
    (i : I) (pos : 0 < w i) : height i = 1 := by
  have hz : ∑ j, w j*(1-height j) = 0 := by
    simp_rw [mul_sub,mul_one,sum_sub_distrib,weight,total,sub_self]
  have nn (j : I) : 0 ≤ w j*(1-height j) := mul_nonneg (hw j) (sub_nonneg.mpr (hh j))
  have le := single_le_sum (fun j _ => nn j) (mem_univ i)
  rw [hz] at le
  have zero := le_antisymm le (nn i)
  have e := (mul_eq_zero.mp zero).resolve_left pos.ne'
  linarith

end ChronologicalReplay
