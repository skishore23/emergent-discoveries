import ArbitraryAffineMinorBound
import ArbitraryAffineMatchedBranch
import ArbitraryAffineSquareArithmetic
import ArbitraryAffineRectangular

namespace ArbitraryAffine

/-- The matrix data consumed by the analytic and finite-counting arguments. -/
def MatrixData : Prop :=
  ∀ (p n : ℕ) [Fact (Nat.Prime p)] (T : Word p n ≃ₗ[ZMod p] Word p n),
    ∃ (k h : ℕ) (_ : MinorPair T.toLinearMap k) (C : MatchedCorrection T.toLinearMap h),
      n-h ≤ Module.finrank (ZMod p) (LinearMap.range C.correction) ∧
      Module.finrank (ZMod p) (LinearMap.range C.correction) ≤ 3*k

/-- Conditional square reduction from the matrix data. -/
theorem square_of_matrix_data (matrix : MatrixData) : squareStatement := by
  intro p q n inst hq hpq D b L off h
  obtain ⟨k, matched, M, C, hs, hk⟩ := matrix p n L.symm
  have hminor := minor_product_window_bound hq hpq D b L off h M
  have hmatched := matched_correction_bound hq hpq D b L off h C
  have hm : matched ≤ n := by simpa using Fintype.card_le_of_injective C.source C.source.injective
  have hcoarse := matched_branch_coarse (show 2 ≤ p by omega) (show 1 ≤ q by omega)
    hm hs hk hmatched
  exact square_arithmetic (show 2 ≤ p by omega) hminor hcoarse

/-- Conditional rectangular reduction from the same matrix data. -/
theorem rectangular_of_matrix_data (matrix : MatrixData) : rectangularStatement :=
  rectangular_of_square (square_of_matrix_data matrix)

end ArbitraryAffine

#print axioms ArbitraryAffine.minor_product_window_bound
#print axioms ArbitraryAffine.matched_correction_bound
#print axioms ArbitraryAffine.rank_fiber_clique_bound
#print axioms ArbitraryAffine.select_and_complete
#print axioms ArbitraryAffine.rectangular_of_square
#print axioms ArbitraryAffine.square_arithmetic
#print axioms ArbitraryAffine.square_of_matrix_data
#print axioms ArbitraryAffine.rectangular_of_matrix_data
