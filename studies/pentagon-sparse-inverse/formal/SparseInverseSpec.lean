import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic

namespace SparseInverse

abbrev Word (n : ℕ) := Fin n → ZMod 5

abbrev Domain {n : ℕ} (D : Finset (Word n)) :=
  {x : Word n // x ∈ D}

def cyclicDistance (a : ZMod 5) : ℕ :=
  min a.val (5 - a.val)

def NativeDistinguishable {n : ℕ} (x y : Word n) : Prop :=
  ∃ i : Fin n, 2 ≤ cyclicDistance (y i - x i)

noncomputable def position {n m : ℕ} {D : Finset (Word n)}
    (b : Domain D → Word m) (offset : Domain D → Fin m → ℝ)
    (x : Domain D) (j : Fin m) : ℝ :=
  ((b x j).val : ℝ) / 5 + offset x j

/-- A single actual coordinate must separate each native distinguishable pair. -/
def Preserves {n m : ℕ} {D : Finset (Word n)}
    (b : Domain D → Word m) (offset : Domain D → Fin m → ℝ) : Prop :=
  (∀ x j, 0 ≤ offset x j ∧ offset x j < 1 / (5 : ℝ)) ∧
    ∀ x y : Domain D, NativeDistinguishable x.val y.val →
      ∃ j : Fin m,
        2 / (5 : ℝ) < |position b offset x j - position b offset y j| ∧
        |position b offset x j - position b offset y j| < 1 - 2 / (5 : ℝ)

/-- Each source label is determined by a fixed finite set of output bins. -/
def LocallyDetermined {n m : ℕ} {D : Finset (Word n)}
    (K : ℕ) (b : Domain D → Word m) : Prop :=
  ∀ i : Fin n, ∃ J : Finset (Fin m), J.card ≤ K ∧
    ∀ x y : Domain D, (∀ j ∈ J, b x j = b y j) → x.val i = y.val i

def L (K : ℕ) : ℕ := 1000000 * (K + 1)^2 * 10^K

/-- Proposed finite-width sparse-inverse bound. -/
def statement : Prop :=
  ∀ (K n m : ℕ), 1 ≤ K → L K * m ≤ (L K + 1) * n →
    ∀ (D : Finset (Word n)) (b : Domain D → Word m)
      (offset : Domain D → Fin m → ℝ),
      Function.Injective b → LocallyDetermined K b → Preserves b offset →
        D.card ^ L K * 2^n ≤ 5^(L K * n)

end SparseInverse

#print SparseInverse.Word
#print SparseInverse.Domain
#print SparseInverse.cyclicDistance
#print SparseInverse.NativeDistinguishable
#print SparseInverse.position
#print SparseInverse.Preserves
#print SparseInverse.LocallyDetermined
#print SparseInverse.L
#print SparseInverse.statement
