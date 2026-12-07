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
