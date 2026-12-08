import Publication.SymmetricParityFiber.Spec
import Mathlib.Data.Finset.Interval

namespace Emergent.SymmetricRank

open scoped Kronecker

/-- Binary subset incidence, with the containing subset in the row. -/
noncomputable def binaryZeta (ι : Type*) [DecidableEq ι] :
    Matrix (Finset ι) (Finset ι) (ZMod 2) :=
  fun S T => if T ⊆ S then 1 else 0

theorem binaryZeta_sq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    binaryZeta ι * binaryZeta ι = 1 := by
  classical
  ext S T
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [binaryZeta,ite_mul,one_mul,zero_mul,← ite_and]
  rw [← Finset.sum_filter]
  have hI : Finset.univ.filter (fun U : Finset ι => U ⊆ S ∧ T ⊆ U) =
      Finset.Icc T S := by
    ext U
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc]
    exact and_comm
  rw [hI]
  by_cases h : T ⊆ S
  · simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_Icc_finset h]
    by_cases he : S = T
    · subst S
      simp
    · have hlt : T.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm he⟩)
      have hpos : S.card - T.card ≠ 0 := by omega
      have htwo : (2 : ZMod 2) = 0 := by decide
      simpa [he,hpos] using htwo
  · have he : S ≠ T := fun e => h (by rw [e])
    have hempty : Finset.Icc T S = ∅ := Finset.Icc_eq_empty h
    simp [hempty,he]

/-- The subset operation on diagonal labels, leaving monomial support unchanged. -/
noncomputable def diagonalFiberZeta (m : ℕ) :
    Matrix (DiagonalFiberLabel m) (DiagonalFiberLabel m) (ZMod 2) :=
  binaryZeta (Fin m) ⊗ₖ (1 : Matrix (Finset (OffDiagonal m)) (Finset (OffDiagonal m)) (ZMod 2))

theorem diagonalFiberZeta_sq (m : ℕ) : diagonalFiberZeta m * diagonalFiberZeta m = 1 := by
  classical
  rw [diagonalFiberZeta, ← Matrix.mul_kronecker_mul, binaryZeta_sq, Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem diagonalFiberZeta_rank (m : ℕ)
    (M : Matrix (DiagonalFiberLabel m) (DiagonalFiberLabel m) (ZMod 2)) :
    (diagonalFiberZeta m * M * (diagonalFiberZeta m).transpose).rank = M.rank := by
  classical
  let Z := diagonalFiberZeta m
  have hZ : Z * Z = 1 := diagonalFiberZeta_sq m
  have ht : Z.transpose * Z.transpose = 1 := by
    rw [← Matrix.transpose_mul, hZ, Matrix.transpose_one]
  have hback : Z * (Z * M * Z.transpose) * Z.transpose = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ, Matrix.one_mul, Matrix.mul_assoc, ht,
      Matrix.mul_one]
  change (Z * M * Z.transpose).rank = M.rank
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc
      M.rank = (Z * (Z * M * Z.transpose) * Z.transpose).rank :=
        congrArg Matrix.rank hback.symm
      _ ≤ (Z * M * Z.transpose).rank :=
        (Matrix.rank_mul_le_left (Z * (Z * M * Z.transpose)) Z.transpose).trans
          (Matrix.rank_mul_le_right Z (Z * M * Z.transpose))

#print axioms diagonalFiberZeta_rank

end Emergent.SymmetricRank
