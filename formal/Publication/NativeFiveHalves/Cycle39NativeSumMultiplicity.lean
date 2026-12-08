import Publication.NativeFiveHalves.Cycle39NativeBoxOffsets

open scoped BigOperators
open Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial (nativeLabelEquiv_apply)

namespace Emergent.BoundedFanIn.NativeSumDeletion

private theorem solve_native_pivot {p n : ℕ} [NeZero p] (s : Fin p) (u : Fin n → Fin p) :
    nativeWordSum (Fin.cons (nativeStart s (nativeWordSum u)) u) = s := by
  apply (ZMod.finEquiv p).injective
  rw [nativeLabelEquiv_apply,nativeLabelEquiv_apply,nativeWordSum_cast,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,nativeStart_cast,nativeWordSum_cast,sub_add_cancel]

/-- The inverse picks the tail freely and solves for the original first symbol. -/
def nativeSumPivotEquiv (p n : ℕ) [NeZero p] :
    (Fin (n+1) → Fin p) ≃ Fin p × (Fin n → Fin p) where
  toFun t := (nativeWordSum t,Fin.tail t)
  invFun s := Fin.cons (nativeStart s.1 (nativeWordSum s.2)) s.2
  right_inv s := Prod.ext (solve_native_pivot s.1 s.2) (by funext i; rfl)
  left_inv t := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change nativeStart (nativeWordSum t) (nativeWordSum (Fin.tail t)) = t 0
      apply (ZMod.finEquiv p).injective
      rw [nativeLabelEquiv_apply,nativeStart_cast,nativeLabelEquiv_apply,
        nativeWordSum_cast,nativeWordSum_cast,Fin.sum_univ_succ]
      simp [Fin.tail,add_sub_cancel_right]
    · rfl

theorem weighted_native_word_sums {p n : ℕ} [NeZero p] (hn : 0 < n) (a : Fin p → ℝ) :
    (∑ t : Fin n → Fin p, a (nativeWordSum t)) = (p : ℝ)^(n-1) * (∑ s : Fin p, a s) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  calc
    _ = ∑ v : Fin p × (Fin k → Fin p), a v.1 :=
      Fintype.sum_equiv (nativeSumPivotEquiv p k) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [nsmul_eq_mul,Finset.mul_sum]

#print axioms weighted_native_word_sums

end Emergent.BoundedFanIn.NativeSumDeletion
