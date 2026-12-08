import Publication.SymmetricParityFiber.Cycle49StrictUpper

namespace Emergent.SymmetricRank

open scoped Kronecker

private theorem left_keep_first {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (Z : Matrix β β (ZMod 2)) (M : Matrix (α × β) (α × β) (ZMod 2))
    (a : α) (d : β) (c : α × β) :
    (((1 : Matrix α α (ZMod 2)) ⊗ₖ Z) * M) (a,d) c = ∑ x, Z d x * M (a,x) c := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp [Matrix.one_apply,ite_mul]

private theorem right_keep_first {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (Z : Matrix β β (ZMod 2)) (M : Matrix (α × β) (α × β) (ZMod 2))
    (r : α × β) (b : α) (c : β) :
    (M * ((1 : Matrix α α (ZMod 2)) ⊗ₖ Z)) r (b,c) = ∑ x, M r (b,x) * Z x c := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp [Matrix.one_apply,ite_mul,mul_ite]

private theorem left_keep_second {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Z : Matrix α α (ZMod 2)) (M : Matrix (α × β) (α × β) (ZMod 2))
    (a : α) (d : β) (c : α × β) :
    ((Z ⊗ₖ (1 : Matrix β β (ZMod 2))) * M) (a,d) c = ∑ x, Z a x * M (x,d) c := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,mul_ite,ite_mul]

private theorem right_keep_second {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Z : Matrix α α (ZMod 2)) (M : Matrix (α × β) (α × β) (ZMod 2))
    (r : α × β) (b : α) (c : β) :
    (M * (Z ⊗ₖ (1 : Matrix β β (ZMod 2)))) r (b,c) = ∑ x, M r (x,c) * Z x b := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,mul_ite]

noncomputable def supportTranslation (m : ℕ) :
    Matrix (DiagonalFiberLabel m) (DiagonalFiberLabel m) (ZMod 2) := by
  classical
  exact fun r c => if (bitSupport (OffDiagonal m)).symm r.2 =
    (bitSupport (OffDiagonal m)).symm c.2 + fiberShiftBit r.1 c.1 then 1 else 0

theorem supportTranslation_rank (m : ℕ) :
    (supportTranslation m).rank = (polarizedTranslation m).rank := by
  classical
  let E := Equiv.prodCongr (bitSupport (Fin m)) (bitSupport (OffDiagonal m))
  have h : Matrix.reindex E E (polarizedTranslation m) = supportTranslation m := by
    ext ⟨A,D⟩ ⟨B,C⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, E, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, polarizedTranslation, supportTranslation]
    rfl
  rw [← h, Matrix.rank_reindex]

noncomputable def strictUpperZeta (m : ℕ) :
    Matrix (DiagonalFiberLabel m) (DiagonalFiberLabel m) (ZMod 2) :=
  1 ⊗ₖ (binaryZeta (OffDiagonal m)).transpose

theorem strictUpperZeta_sq (m : ℕ) : strictUpperZeta m * strictUpperZeta m = 1 := by
  classical
  rw [strictUpperZeta, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.transpose_mul, binaryZeta_sq, Matrix.transpose_one, Matrix.one_kronecker_one]

noncomputable def preMobiusParity (m : ℕ) :
    Matrix (DiagonalFiberLabel m) (DiagonalFiberLabel m) (ZMod 2) :=
  fun r c => if c.2 ⊆ r.2 then ∏ e ∈ r.2 \ c.2, fiberShiftBit r.1 c.1 e else 0

theorem strictUpper_conjugation (m : ℕ) :
    strictUpperZeta m * supportTranslation m * strictUpperZeta m = preMobiusParity m := by
  classical
  ext ⟨A,D⟩ ⟨B,C⟩
  rw [Matrix.mul_assoc]
  simp only [strictUpperZeta, left_keep_first, right_keep_first, supportTranslation]
  have h (x y : OffBits m) (g : OffBits m) : x = y+g ↔ y = x+g := by
    have hc (z : OffBits m) : z+g+g = z := by
      funext i
      simp only [Pi.add_apply, add_assoc, binary_add_self, add_zero]
    constructor
    · intro hh
      rw [hh,hc]
    · intro hh
      rw [hh,hc]
  simp only [h ((bitSupport (OffDiagonal m)).symm _) ((bitSupport (OffDiagonal m)).symm _),
    Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact shifted_support_entry (fiberShiftBit A B) C D

theorem preMobius_rank (m : ℕ) : (preMobiusParity m).rank = (supportTranslation m).rank := by
  classical
  let Z := strictUpperZeta m
  let P := supportTranslation m
  have hz : Z * Z = 1 := strictUpperZeta_sq m
  have hh : Z * (preMobiusParity m) * Z = P := by
    rw [← strictUpper_conjugation]
    change Z * (Z * P * Z) * Z = P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.one_mul, Matrix.mul_assoc, hz,
      Matrix.mul_one]
  apply le_antisymm
  · rw [← strictUpper_conjugation]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · exact (congrArg Matrix.rank hh.symm).le.trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem diagonal_sum_entry (m : ℕ) :
    diagonalFiberZeta m * preMobiusParity m * (diagonalFiberZeta m).transpose =
      diagonalFiberParity m := by
  classical
  have ht : (diagonalFiberZeta m).transpose = (binaryZeta (Fin m)).transpose ⊗ₖ
      (1 : Matrix (Finset (OffDiagonal m)) (Finset (OffDiagonal m)) (ZMod 2)) := by
    ext ⟨a,d⟩ ⟨b,c⟩
    change binaryZeta (Fin m) b a *
        (1 : Matrix (Finset (OffDiagonal m)) (Finset (OffDiagonal m)) (ZMod 2)).transpose d c =
      binaryZeta (Fin m) b a *
        (1 : Matrix (Finset (OffDiagonal m)) (Finset (OffDiagonal m)) (ZMod 2)) d c
    rw [Matrix.transpose_one]
  ext ⟨S,D⟩ ⟨T,C⟩
  rw [Matrix.mul_assoc, ht]
  simp only [diagonalFiberZeta,
    left_keep_second,right_keep_second, preMobiusParity,diagonalFiberParity]
  by_cases h : C ⊆ D
  · simp only [h, ite_true,binaryZeta,Matrix.transpose_apply,ite_mul,mul_ite, one_mul,
      mul_one,zero_mul,mul_zero, ← Finset.sum_filter, fiberMobiusCoefficient]
    have hp (A : Finset (Fin m)) : Finset.univ.filter (fun B => B ⊆ A) = A.powerset := by
      ext B
      simp
    simp only [hp]
  · simp [h]

theorem nativeDiagonalFiberRankEquality_proved : NativeDiagonalFiberRankEquality := by
  intro m
  calc
    (nativeParity m).rank = (polarizedTranslation m).rank := native_rank_polarized m
    _ = (supportTranslation m).rank := (supportTranslation_rank m).symm
    _ = (preMobiusParity m).rank := (preMobius_rank m).symm
    _ = (diagonalFiberParity m).rank := by
      rw [← diagonal_sum_entry, diagonalFiberZeta_rank]

#print axioms nativeDiagonalFiberRankEquality_proved

end Emergent.SymmetricRank
