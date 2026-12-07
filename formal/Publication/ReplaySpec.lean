module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace ReplaySpec

open scoped BigOperators

/-- A shared state with `m` values and independent local draws from two distributions
on `n` labels conditional on the state. Zero-weight states are permitted. -/
structure Law (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n m : ℕ) where
  w : Fin m → K
  a : Fin m → Fin n → K
  b : Fin m → Fin n → K
  wn : ∀ s, 0 ≤ w s
  an : ∀ s i, 0 ≤ a s i
  bn : ∀ s i, 0 ≤ b s i
  wt : ∑ s, w s = 1
  atotal : ∀ s, ∑ i, a s i = 1
  btotal : ∀ s, ∑ i, b s i = 1

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Law.joint {n m : ℕ} (l : Law K n m) (i j : Fin n) : K :=
  ∑ s, l.w s * l.a s i * l.b s j

def diagonal {n : ℕ} (i j : Fin n) : K := if i = j then 1/(n : K) else 0

def Law.tv {n m : ℕ} (l : Law K n m) : K :=
  (∑ i, ∑ j, |l.joint i j - diagonal i j|)/2

def Law.firstUniform {n m : ℕ} (l : Law ℝ n m) : Prop :=
  ∀ i, ∑ j, l.joint i j = 1/(n : ℝ)

def Law.secondUniform {n m : ℕ} (l : Law ℝ n m) : Prop :=
  ∀ j, ∑ i, l.joint i j = 1/(n : ℝ)

def base (n m : ℕ) : ℕ := Nat.sqrt (n / m)

def remainder (n m : ℕ) : ℕ := n - m * (base n m)^2

def largeRows (n m : ℕ) : ℕ := remainder n m / (2 * base n m + 1)

def residue (n m : ℕ) : ℕ := remainder n m % (2 * base n m + 1)

noncomputable def fractionalRoot (n m : ℕ) : ℝ :=
  Real.sqrt ((base n m : ℝ)^2 + residue n m) - (base n m : ℝ)

noncomputable def optimum (n m : ℕ) : ℝ :=
  1 - (((m * base n m + largeRows n m : ℕ) : ℝ) + (fractionalRoot n m)^2) / n

/-- The two minima are attained. Requiring either marginal to be uniform
already gives the lower bound realized with both marginals uniform. -/
def statement : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    ((∀ l : Law ℝ n m, optimum n m ≤ l.tv) ∧ (∃ l : Law ℝ n m, l.tv = optimum n m)) ∧
    ((∀ l : Law ℝ n m, l.firstUniform ∨ l.secondUniform → 1 - (m : ℝ)/n ≤ l.tv) ∧
      (∃ l : Law ℝ n m, l.firstUniform ∧ l.secondUniform ∧ l.tv = 1 - (m : ℝ)/n))

end ReplaySpec
