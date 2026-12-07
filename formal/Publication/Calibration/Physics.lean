module

public import Publication.CalibrationSpec
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
namespace Release

def observed [Fintype ι] (R : Mat ι) (d : Vec ι) (y g : Vec ι) : Prop :=
  sym R ∧ positive R ∧ diag R = d ∧ mv R y = g

def twoSupport [DecidableEq ι] (i j : ι) (y : Vec ι) : Prop :=
  i ≠ j ∧ y i ≠ 0 ∧ y j ≠ 0 ∧ ∀ k, k ≠ i → k ≠ j → y k = 0

/-- In the reduced coordinates the scalar axis is unit-normalized.
The physical change of basis must be orthonormal before applying this model. -/
def blockResponse [Fintype ι] (a : ℝ) (c : Vec ι) (B : Mat ι)
    (x : ℝ) (z : Vec ι) (f : ℝ) (g : Vec ι) : Prop :=
  a*x + dot c z = f ∧ ∀ i, c i*x + mv B z i = g i

noncomputable def schur (a : ℝ) (c : Vec ι) (B : Mat ι) : Mat ι :=
  fun i j => B i j - c i*c j/a

noncomputable def reducedForce (a f : ℝ) (c g : Vec ι) : Vec ι :=
  fun i => g i - c i*f/a

noncomputable def liftBlock (a : ℝ) (c : Vec ι) (S : Mat ι) : Mat ι :=
  fun i j => S i j + c i*c j/a

def blockPositive [Fintype ι] (a : ℝ) (c : Vec ι) (B : Mat ι) : Prop :=
  ∀ (x : ℝ) (z : Vec ι), (x ≠ 0 ∨ z ≠ 0) →
    0 < a*x^2 + 2*x*dot c z + dot z (mv B z)

end Release
