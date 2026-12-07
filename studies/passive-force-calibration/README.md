# Exact calibration of a passive resistance

Two four-coordinate devices have unit clamp diagonals. Apply force \((1,1,1,1)\) and both return velocity \((2,2,0,0)\). Apply the next force at the first coordinate with zero observed velocity and both return \((-2/3,-2/3,4/3,0)\). An ordinary exact inverse given those readings still has one free parameter. A third force at the first coordinate separates the two devices. In dimension \(n\ge1\), the sharp deterministic worst-case count is \(n-1\) released force probes.

## Reproduce the example

Device A has a symmetric resistance with unit diagonal, entry \(R_{12}=-1/2\), and every other strictly upper-triangular entry \(1/4\). Device B increases \(R_{14}\) by \(1/4\) and decreases \(R_{24}\) by \(1/4\), together with their symmetric entries. Both matrices are strictly positive definite. The third force returns \((2,4/3,-2/3,-2/3)\) for A and \((7/3,4/3,-2/3,-1)\) for B. The exact arithmetic replay checks positive definiteness, the full original equation \(R y=g\), the force choices and the ordinary inverse ranks. The ranks are 3, 5 and 6 among the six unknown entries. Different responses in the first two calls, or an alternative resistance surviving the third, would fail the respective fixture checks.

```sh
python3 studies/passive-force-calibration/replay.py studies/passive-force-calibration/fixture.json
```

## Why adaptation leaves a worst case

The instrument gives the diagonal entries of a fixed symmetric positive-definite resistance \(R\). Each call applies a chosen real vector \(g\) and sees the complete solution of \(R y=g\). A deterministic policy may choose each new force using all previous replies. Two plants can yield the entire same transcript below \(n-1\) calls; their equality of replies also makes the policy choose the same forces. The statement holds for any fixed positive clamp diagonal.

After a nonzero query, choose a passive plant whose response has exactly two nonzero coordinates. Rotate in that coordinate pair to align the response with one unit axis. The observed force then fixes the corresponding resistance column. Eliminating that column by a Schur complement leaves a smaller symmetric positive-definite resistance with prescribed diagonal. Reduce each next force and lift its complete velocity through the same formulas. The reduced plants lift injectively, so an ambiguity at the end produces two distinct original fixed plants. Zero force has a known zero reply. Conversely, \(n-1\) independent forces give independent velocities. A difference between compatible resistance matrices would then have rank at most one and zero diagonal. Symmetry and the two-by-two principal minors force the difference to vanish.

The direct matrix-vector query problem for symmetric positive-definite matrices is established. Its rank-one indistinguishability construction changes the diagonal. The present setting supplies that diagonal while the chosen input is force, so an informative velocity cannot be prescribed. The lower proof uses exact passivity and preserves the original force measurements under the Schur reduction. This result bears on experiment design when exact clamp and complete release measurements are available. The example uses exact synthetic data. Noise, finite precision, physical device validation, pre-existing spectral bounds, and randomized guarantees against a fixed plant are outside the demonstrated scope. Ordinary exact inversion confirms the same ambiguities. [Related direct matrix-vector recovery](https://doi.org/10.1002/nla.2531)

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

namespace Release

abbrev Vec (ι : Type*) := ι → ℝ
abbrev Mat (ι : Type*) := ι → ι → ℝ

def sym (R : Mat ι) : Prop := ∀ i j, R i j = R j i
def diag (R : Mat ι) : Vec ι := fun i => R i i
def dot [Fintype ι] (x y : Vec ι) : ℝ := ∑ i, x i * y i
def mv [Fintype ι] (R : Mat ι) (x : Vec ι) : Vec ι := fun i => dot (R i) x

def positive [Fintype ι] (R : Mat ι) : Prop :=
  ∀ x : Vec ι, x ≠ 0 → 0 < dot x (mv R x)

def Plant {I : Type*} [Fintype I] (d : Vec I) :=
  {R : Mat I // sym R ∧ positive R ∧ diag R = d}

def PosDiagonal (n : ℕ) := {d : Vec (Fin n) // ∀ i, 0 < d i}

def ValidResponse {I : Type*} [Fintype I] {d : Vec I} (R : Plant d)
    (response : Vec I → Vec I) : Prop :=
  ∀ force, mv R.val (response force) = force

end Release

namespace AdaptiveTranscript

/-- The next force may be any deterministic function of the full response. -/
inductive Policy (V : Type*) : ℕ → Type _ where
  | done : Policy V 0
  | ask {k : ℕ} (force : V) (next : V → Policy V k) : Policy V (k+1)

def Policy.answers {V : Type*} (response : V → V) {k : ℕ} : Policy V k → List V
  | .done => []
  | .ask force next => response force :: (next (response force)).answers response

end AdaptiveTranscript

namespace CalibrationSpec

open Release

/-- One clamp diagonal is fixed. A release observes all velocities solving
R y = force for the same fixed passive resistance at every call. -/
def statement : Prop :=
  (∀ n k : ℕ, ∀ d : PosDiagonal n, ∀ p : AdaptiveTranscript.Policy (Vec (Fin n)) k,
    k+1 < n → ∃ R S : Plant d.val, R ≠ S ∧
      ∃ r s : Vec (Fin n) → Vec (Fin n),
        ValidResponse R r ∧ ValidResponse S s ∧ p.answers r = p.answers s) ∧
  (∀ n : ℕ, ∀ d : PosDiagonal n, ∀ R S : Plant d.val, ∀ f : Fin (n-1) → Vec (Fin n),
    LinearIndependent ℝ f → ∀ r s : Vec (Fin n) → Vec (Fin n),
      ValidResponse R r → ValidResponse S s → (∀ j, r (f j) = s (f j)) → R = S)

end CalibrationSpec
```

[Independent scope and significance review](../../formal/reviews/passive-force-calibration.json)

<!-- END LEAN CLAIM -->
