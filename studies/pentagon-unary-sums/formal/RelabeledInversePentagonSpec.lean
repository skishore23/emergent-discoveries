import RelabeledInverseSpec
import ArbitraryAffineWindowCount
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RelabeledInverse

open ArbitraryAffine (Word)

/-- Columns are successive differences in the original cyclic physical labels. -/
def chordMatrix {n m : ℕ} (g : UnaryTerms 5 n m) (s : Word 5 m) :
    Matrix (Fin n) (Fin m) (ZMod 5) :=
  fun i j => g j (s j + 1) i - g j (s j) i

def HasCommonChordMinors {n m : ℕ} (g : UnaryTerms 5 n m) (s : Word 5 m) (k : ℕ) : Prop :=
  ∃ (rows : Fin k ↪ Fin n) (left right : Fin k ↪ Fin m),
    Disjoint (Set.range left) (Set.range right) ∧
    IsUnit ((chordMatrix g s).submatrix rows left).det ∧
    IsUnit ((chordMatrix g s).submatrix rows right).det

/-- The finite occupancy claim after two independent thinnings of the
common rows. The factor is 1 - (1 / 5)^2 * (1 - 7 / 8). -/
def pentagonCommonChordLoss : Prop :=
  ∀ (n m k : ℕ) (B : Finset (Word 5 m)) (a : Word 5 n)
    (g : UnaryTerms 5 n m) (s₀ : Word 5 m),
    HasCommonChordMinors g s₀ k →
    (∀ (s : Word 5 m) (i : Fin n),
      ((ArbitraryAffine.restricted B (fun y => y) 2 s).image
        (fun y => unaryDecoder a g y i)).card ≤ 2) →
    B.card * 200^k ≤ 5^m * 199^k

end RelabeledInverse

#print RelabeledInverse.chordMatrix
#print RelabeledInverse.HasCommonChordMinors
#print RelabeledInverse.pentagonCommonChordLoss
