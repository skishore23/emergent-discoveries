# Exact diagonal-fiber rank for symmetric binary parity

At dimension two, a native vertex is a symmetric binary matrix described by two diagonal bits and one off-diagonal bit. The parity matrix sends a column to its translates by $xx^{\mathsf T}$ for all binary $x$, including zero. There are four distinct shifts. Two distinct vertices can therefore be compared by checking whether their difference is one of these rank-at-most-one shifts.

In the diagonal-fiber expression, use row diagonal label $\{0\}$, column diagonal label $\{1\}$, and an empty input off-diagonal support. For the output support consisting of the single edge, exactly one pair of diagonal subsets activates the edge, so the entry is one. If both off-diagonal supports contain that edge, the support difference is empty and all four subset pairs contribute one. Their sum is zero over the binary field. This illustrates why the full subset transform matters.

The formal statement gives equality of the binary rank of the original full-parity matrix and the rank of the transformed matrix at every dimension. The proof reindexes the upper triangle, applies an invertible quadratic fiber relabeling, conjugates the off-diagonal translations into square-zero multiplication, and applies two invertible Boolean subset transforms. It retains the zero shift and the full coupling between different diagonal fibers. This supplies an exact representation for Equation (21), which asks about normalized native rank. An asymptotic rank bound remains open. [Original parity matrix and Equation (21)](https://arxiv.org/html/2610.01733v1#S6)

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Emergent.SymmetricRank

abbrev Upper (m : ℕ) := {e : Fin m × Fin m // e.1 ≤ e.2}

abbrev Vertex (m : ℕ) := Upper m → ZMod 2

def rankOne {m : ℕ} (x : Fin m → ZMod 2) : Vertex m :=
  fun e => x e.val.1 * x e.val.2

noncomputable def nativeParity (m : ℕ) : Matrix (Vertex m) (Vertex m) (ZMod 2) := by
  classical
  exact fun v u => ∑ x : Fin m → ZMod 2, if v = u + rankOne x then 1 else 0

end Emergent.SymmetricRank

namespace Emergent.SymmetricRank

abbrev OffDiagonal (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

/-- The diagonal subset and the square-free off-diagonal monomial support. -/
abbrev DiagonalFiberLabel (m : ℕ) := Finset (Fin m) × Finset (OffDiagonal m)

def subsetBit {m : ℕ} (A : Finset (Fin m)) (i : Fin m) : ZMod 2 :=
  if i ∈ A then 1 else 0

/-- The off-diagonal coordinate of the polarized translation. -/
def fiberShiftBit {m : ℕ} (A B : Finset (Fin m)) (e : OffDiagonal m) : ZMod 2 :=
  subsetBit A e.val.1 * subsetBit B e.val.2 +
    subsetBit A e.val.2 * subsetBit B e.val.1

/-- Both Boolean subset transforms applied to the shift coefficient of support E. -/
def fiberMobiusCoefficient {m : ℕ} (S T : Finset (Fin m)) (E : Finset (OffDiagonal m)) :
    ZMod 2 :=
  ∑ A ∈ S.powerset, ∑ B ∈ T.powerset, ∏ e ∈ E, fiberShiftBit A B e

/-- Full binary matrix, with output label in the row and input label in the column. -/
def diagonalFiberParity (m : ℕ) :
    Matrix (DiagonalFiberLabel m) (DiagonalFiberLabel m) (ZMod 2) :=
  fun row col =>
    if col.2 ⊆ row.2 then fiberMobiusCoefficient row.1 col.1 (row.2 \ col.2) else 0

/-- Equality of the native parity rank and the full diagonal-fiber rank. -/
def NativeDiagonalFiberRankEquality : Prop :=
  ∀ m : ℕ, (nativeParity m).rank = (diagonalFiberParity m).rank

end Emergent.SymmetricRank
```

[Independent scope and significance review](../../formal/reviews/symmetric-parity-fiber.json)

<!-- END LEAN CLAIM -->
