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
