import ArbitraryAffineConditional
import ArbitraryAffineSmallMinor

open Matrix
open scoped BigOperators

namespace ArbitraryAffine

variable {p n k : ℕ} [Fact (Nat.Prime p)]

private theorem minor_apply (T : Word p n →ₗ[ZMod p] Word p n)
    (r c : Fin k ↪ Fin n) (u : Word p k) (i : Fin k) :
    T (onColumns c u) (r i) = ((T.toMatrix'.submatrix r c) *ᵥ u) i := by
  classical
  rw [← LinearMap.toMatrix'_mulVec T (onColumns c u)]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  calc
    (∑ j, T.toMatrix' (r i) j * onColumns c u j) =
        ∑ j ∈ Finset.univ.image c, T.toMatrix' (r i) j * onColumns c u j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hj' : j ∉ Set.range c := fun ⟨a, ha⟩ =>
        hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      rw [onColumns_zero_of_outside c u hj', mul_zero]
    _ = _ := by rw [Finset.sum_image c.injective.injOn]; simp

private noncomputable def adaptMinor {T : Word p n →ₗ[ZMod p] Word p n}
    (M : ArbitraryAffineMatrix.MinorPair T.toMatrix' k) : MinorPair T k where
  rows := M.rows
  left := M.left
  right := M.right
  disjoint := Set.disjoint_left.mpr (fun _ ⟨i, hi⟩ ⟨j, hj⟩ =>
    M.disjoint i j (hi.trans hj.symm))
  leftEquiv := ArbitraryAffineMatrix.minorEquiv _ M.rows M.left M.left_unit
  rightEquiv := ArbitraryAffineMatrix.minorEquiv _ M.rows M.right M.right_unit
  left_apply := minor_apply T M.rows M.left
  right_apply := minor_apply T M.rows M.right

theorem matrix_data : MatrixData := by
  intro p n inst T
  have hunit : IsUnit T.toLinearMap.toMatrix'.det := by
    simpa using inverseMatrix_unit T.symm
  obtain ⟨k, M, S, Q, h, r, c, hsum, hs, hQ, hmatch, hm⟩ :=
    ArbitraryAffineMatrix.invertible_dichotomy _ hunit
  have hlin : T.toLinearMap = S.mulVecLin + Q.mulVecLin := by
    apply LinearMap.ext
    intro x
    funext i
    change T x i = (S *ᵥ x) i + (Q *ᵥ x) i
    have he := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod p) => (A *ᵥ x) i) hsum
    simpa only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, Matrix.add_mulVec, Pi.add_apply] using he
  let C := MatchedCorrection.ofDecomposition hlin r c (fun i => S (r i) (c i)) hm
    (fun x i => ArbitraryAffineMatrix.matched_apply S hs (r i) (c i) (hm i) x)
  have hrank : Module.finrank (ZMod p) (LinearMap.range C.correction) = Q.rank := rfl
  refine ⟨k, h, adaptMinor M, C, ?_, ?_⟩
  · rw [hrank]
    omega
  · rwa [hrank]

theorem square_bound : squareStatement :=
  square_of_matrix_data matrix_data

theorem rectangular_bound : rectangularStatement :=
  rectangular_of_matrix_data matrix_data

end ArbitraryAffine

#print axioms ArbitraryAffine.square_bound
#print axioms ArbitraryAffine.rectangular_bound
