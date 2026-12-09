import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace TopologyChallenge

def PeriodDoublingRecurrence (u : ℕ → ℤ) : Prop :=
  ∀ n, u (2*n) = 0 ∧ u (2*n+1) = 1-u n

def winding (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  (n : ℤ) + ∑ i ∈ Finset.range n, u i

def BoundedWindingDeviation (u : ℕ → ℤ) (rate : ℝ) : Prop :=
  ∃ bound : ℝ, ∀ n : ℕ, |(winding u n : ℝ) - rate * (n : ℝ)| ≤ bound

def BundleObstructionStatement : Prop :=
  ∀ u : ℕ → ℤ, PeriodDoublingRecurrence u → ∀ rate : ℝ, ¬ BoundedWindingDeviation u rate

end TopologyChallenge
