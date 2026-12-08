import Publication.NativeFiveHalves.Cycle37NativeCyclicAlgebra

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

private theorem interval_power_expansion (p q n : ℕ) :
    nativeInterval p q ^ n =
      ∑ u : Fin n → Fin q, AddMonoidAlgebra.single (∑ i, (u i).val : ZMod p) (1 : ℚ) := by
  classical
  have hi : nativeInterval p q =
      ∑ i : Fin q, AddMonoidAlgebra.single (i.val : ZMod p) (1 : ℚ) := by
    unfold nativeInterval series
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => AddMonoidAlgebra.single (j : ZMod p) (1 : ℚ))]
    simp only [nativeShift_pow]
  calc
    _ = ∏ _i : Fin n, ∑ j : Fin q, AddMonoidAlgebra.single (j.val : ZMod p) (1 : ℚ) := by
      simp [hi]
    _ = ∑ u : Fin n → Fin q, ∏ i, AddMonoidAlgebra.single ((u i).val : ZMod p) (1 : ℚ) := by
      simpa using (Finset.prod_univ_sum
        (fun _ : Fin n => (Finset.univ : Finset (Fin q)))
        (fun _ j => AddMonoidAlgebra.single (j.val : ZMod p) (1 : ℚ)))
    _ = _ := by simp

theorem nativeBoxMatrix_coeff {p q n : ℕ} (t x : Fin p) :
    ((nativeInterval p q ^ n).coeff ((x.val : ZMod p) - t.val) : ℝ) =
      intervalBoxMatrix p q n t x := by
  classical
  rw [interval_power_expansion]
  simp only [intervalBoxMatrix, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_single, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  have he : (∑ i, ((u i).val : ZMod p)) = (x.val : ZMod p) - t.val ↔
      (t.val + ∑ i, (u i).val) % p = x.val := by
    rw [eq_sub_iff_add_eq,add_comm,← Nat.cast_sum,← Nat.cast_add,ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt x.isLt]
  by_cases h : (∑ i, ((u i).val : ZMod p)) = (x.val : ZMod p) - t.val
  · simp [h,he.mp h]
  · have hh : ¬ (t.val + ∑ i, (u i).val) % p = x.val := fun h' => h (he.mpr h')
    simp [h,hh]

theorem nativeBoxMatrix_acts {p q n : ℕ} [NeZero p] (a : NativeAlgebra p) (x : Fin p) :
    (nativeRead (nativeInterval p q ^ n * a) x : ℝ) =
      ∑ t : Fin p, intervalBoxMatrix p q n t x * (nativeRead a t : ℝ) := by
  classical
  unfold nativeRead
  rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  push_cast
  calc
    _ = ∑ t : Fin p,
        ((nativeInterval p q ^ n).coeff ((x.val : ZMod p) - t.val) : ℝ) *
          (a.coeff (t.val : ZMod p) : ℝ) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      intro t
      simp [nativeLabelEquiv_apply,sub_eq_add_neg]
    _ = _ := by simp only [nativeBoxMatrix_coeff]

#print axioms nativeBoxMatrix_acts

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
