import Publication.NativeFiveHalves.Cycle37StrictBoxWeights

open scoped BigOperators
open Emergent.BoundedFanIn.SumDeletionProof (arcOffset inArc)
open Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial (nativeLabelEquiv_apply)

namespace Emergent.BoundedFanIn.NativeSumDeletion

def nativeWordSum {p n : ℕ} [NeZero p] (x : Fin n → Fin p) : Fin p :=
  ⟨(∑ i, (x i).val) % p,Nat.mod_lt _ (NeZero.pos p)⟩

theorem nativeWordSum_cast {p n : ℕ} [NeZero p] (x : Fin n → Fin p) :
    ((nativeWordSum x).val : ZMod p) = ∑ i, ((x i).val : ZMod p) := by
  simp [nativeWordSum,Nat.cast_sum]

theorem nativeSubLabel_val {p : ℕ} [NeZero p] (x t : Fin p) :
    ((x.val : ZMod p) - t.val).val = arcOffset t x := by
  have hx : (x.val : ZMod p).val = x.val := ZMod.val_natCast_of_lt x.isLt
  have ht : (t.val : ZMod p).val = t.val := ZMod.val_natCast_of_lt t.isLt
  unfold arcOffset
  by_cases h : t.val ≤ x.val
  · rw [ite_eq_left h, ZMod.val_sub (by simpa only [hx,ht] using h),hx,ht]
  · have htn : (t.val : ZMod p) ≠ 0 := by
      intro he
      rw [he,ZMod.val_zero] at ht
      omega
    have : NeZero (t.val : ZMod p) := ⟨htn⟩
    rw [ite_eq_right h, sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero,hx,ht]
    have hh : x.val+(p-t.val)=x.val+p-t.val := by have := t.isLt; omega
    rw [hh,Nat.mod_eq_of_lt (by have := t.isLt; omega)]

def nativeStart {p q : ℕ} [NeZero p] (x : Fin p) (u : Fin q) : Fin p :=
  (ZMod.finEquiv p).symm ((x.val : ZMod p) - u.val)

theorem nativeStart_cast {p q : ℕ} [NeZero p] (x : Fin p) (u : Fin q) :
    ((nativeStart x u).val : ZMod p) = (x.val : ZMod p) - u.val := by
  rw [← nativeLabelEquiv_apply,nativeStart]
  exact (ZMod.finEquiv p).apply_symm_apply _

theorem arcOffset_nativeStart {p q : ℕ} [NeZero p] (hqp : q ≤ p) (x : Fin p) (u : Fin q) :
    arcOffset (nativeStart x u) x = u.val := by
  rw [← nativeSubLabel_val,nativeStart_cast,sub_sub_cancel]
  exact ZMod.val_natCast_of_lt (u.isLt.trans_le hqp)

theorem nativeStart_arcOffset {p q : ℕ} [NeZero p] (x t : Fin p) (h : inArc q t x) :
    nativeStart x (⟨arcOffset t x,h⟩ : Fin q) = t := by
  apply (ZMod.finEquiv p).injective
  rw [nativeLabelEquiv_apply,nativeStart_cast,nativeLabelEquiv_apply]
  change (x.val : ZMod p) - (arcOffset t x : ℕ) = t.val
  rw [← nativeSubLabel_val,ZMod.natCast_zmod_val,sub_sub_cancel]

def nativeBoxOffsets {p q n : ℕ} [NeZero p] (hqp : q ≤ p) (x : Fin n → Fin p) :
    {t : Fin n → Fin p // ∀ i, inArc q (t i) (x i)} ≃ (Fin n → Fin q) where
  toFun t i := ⟨arcOffset (t.val i) (x i),t.property i⟩
  invFun u := ⟨fun i => nativeStart (x i) (u i),fun i => by
    change arcOffset (nativeStart (x i) (u i)) (x i) < q
    rw [arcOffset_nativeStart hqp]
    exact (u i).isLt⟩
  left_inv t := Subtype.ext (funext fun i => nativeStart_arcOffset (x i) (t.val i) (t.property i))
  right_inv u := funext fun i => Fin.ext (arcOffset_nativeStart hqp (x i) (u i))

theorem nativeStartWord_sum_iff {p q n : ℕ} [NeZero p]
    (x : Fin n → Fin p) (u : Fin n → Fin q) (s : Fin p) :
    (s.val + ∑ i, (u i).val) % p = (nativeWordSum x).val ↔
      s = nativeWordSum (fun i => nativeStart (x i) (u i)) := by
  have h : ((nativeWordSum (fun i => nativeStart (x i) (u i))).val : ZMod p) =
      ((nativeWordSum x).val : ZMod p) - ((∑ i, (u i).val : ℕ) : ZMod p) := by
    rw [nativeWordSum_cast,nativeWordSum_cast,Nat.cast_sum]
    simp only [nativeStart_cast]
    rw [Finset.sum_sub_distrib]
  rw [← Nat.mod_eq_of_lt (nativeWordSum x).isLt, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_add, ← eq_sub_iff_add_eq, ← h, ← nativeLabelEquiv_apply, ← nativeLabelEquiv_apply]
  exact (ZMod.finEquiv p).injective.eq_iff

theorem weighted_native_box_coverage {p q n : ℕ} [NeZero p]
    (hqp : q ≤ p) (x : Fin n → Fin p) (a : Fin p → ℝ) :
    (∑ t : Fin n → Fin p, if ∀ i, inArc q (t i) (x i) then a (nativeWordSum t) else 0) =
      ∑ s : Fin p, intervalBoxMatrix p q n s (nativeWordSum x) * a s := by
  classical
  calc
    _ = ∑ t : {t : Fin n → Fin p // ∀ i, inArc q (t i) (x i)}, a (nativeWordSum t.val) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun _ => by simp) (fun t => a (nativeWordSum t))
    _ = ∑ u : Fin n → Fin q, a (nativeWordSum (fun i => nativeStart (x i) (u i))) :=
      Fintype.sum_equiv (nativeBoxOffsets hqp x) _ _ (fun t =>
        congrArg (fun w => a (nativeWordSum w))
          (congrArg Subtype.val ((nativeBoxOffsets hqp x).symm_apply_apply t)).symm)
    _ = _ := by
      unfold intervalBoxMatrix
      simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
      rw [Finset.sum_comm]
      simp only [nativeStartWord_sum_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

#print axioms weighted_native_box_coverage

end Emergent.BoundedFanIn.NativeSumDeletion
