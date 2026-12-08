import Publication.NativeFiveHalves.Cycle37DeletedDemand

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

theorem boxMatrix_nonneg {p q n : ℕ} (t x : Fin p) :
    0 ≤ intervalBoxMatrix p q n t x := by
  unfold intervalBoxMatrix
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem boxMatrix_row_sum {p q n : ℕ} (hp : 0 < p) (t : Fin p) :
    ∑ x : Fin p, intervalBoxMatrix p q n t x = (q : ℝ)^n := by
  classical
  unfold intervalBoxMatrix
  rw [Finset.sum_comm]
  have he (u : Fin n → Fin q) :
      (∑ x : Fin p, if (t.val + ∑ i, (u i).val) % p = x.val then (1 : ℝ) else 0) = 1 := by
    let a : Fin p := ⟨(t.val + ∑ i, (u i).val) % p,Nat.mod_lt _ hp⟩
    have hh (x : Fin p) : (t.val + ∑ i, (u i).val) % p = x.val ↔ a = x :=
      ⟨fun h => Fin.ext h,congrArg Fin.val⟩
    simp only [hh,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [he]

theorem boxMatrix_col_sum {p q n : ℕ} (hp : 0 < p) (x : Fin p) :
    ∑ t : Fin p, intervalBoxMatrix p q n t x = (q : ℝ)^n := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  unfold intervalBoxMatrix
  rw [Finset.sum_comm]
  have he (u : Fin n → Fin q) :
      (∑ t : Fin p, if (t.val + ∑ i, (u i).val) % p = x.val then (1 : ℝ) else 0) = 1 := by
    let a := (ZMod.finEquiv p).symm ((x.val : ZMod p) - ((∑ i, (u i).val : ℕ) : ZMod p))
    have hh (t : Fin p) : (t.val + ∑ i, (u i).val) % p = x.val ↔ t = a := by
      rw [← Nat.mod_eq_of_lt x.isLt, ← ZMod.natCast_eq_natCast_iff']
      rw [Nat.cast_add, ← eq_sub_iff_add_eq]
      rw [← nativeLabelEquiv_apply]
      exact (ZMod.finEquiv p).eq_symm_apply.symm
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [he]

/-- Strictly cheaper nonnegative weights indexed by original box-start sums.
The final lift from these weights to a cover indexed by native words is separate. -/
theorem strict_box_sum_weights {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (E : Finset (Fin p)) (hE : ¬ HasUntouchedGcdClass q E) :
    ∃ a : Fin p → ℝ, (∀ t, 0 ≤ a t) ∧
      (∀ x ∉ E, ∑ t : Fin p, intervalBoxMatrix p q n t x * a t = 1) ∧
      (∑ t, a t) < (p : ℝ)/(q : ℝ)^n := by
  classical
  obtain ⟨w,v,_,hz,hw,hv⟩ := deleted_native_box_perturbation hp hq hn E hE
  have hq' : 0 < (q : ℝ)^n := by positivity
  have hsum : (q : ℝ)^n * (∑ t : Fin p, (v t : ℝ)) = Nat.gcd p q := by
    have hs : ∑ x : Fin p, (w x : ℝ) = Nat.gcd p q := by exact_mod_cast hw
    rw [← hs]
    simp_rw [← hv]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_mul,boxMatrix_row_sum hp]
  have hvpos : 0 < ∑ t : Fin p, (v t : ℝ) := by
    apply pos_of_mul_pos_right (hsum ▸ (by exact_mod_cast Nat.gcd_pos_of_pos_left q hp)) hq'.le
  let D : ℝ := 1 + ∑ t : Fin p, |(v t : ℝ)|
  have hpD : 0 < D := by
    have hnon : 0 ≤ ∑ t : Fin p, |(v t : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [D]
    linarith
  let base : ℝ := ((q : ℝ)^n)⁻¹
  let e : ℝ := base / D
  have he : 0 < e := by dsimp [e,base]; positivity
  let a (t : Fin p) : ℝ := base-e*(v t : ℝ)
  refine ⟨a,?_,?_,?_⟩
  · intro t
    have ht : (v t : ℝ) ≤ D := by
      have hl : |(v t : ℝ)| ≤ ∑ u : Fin p, |(v u : ℝ)| :=
        Finset.single_le_sum (f := fun u : Fin p => |(v u : ℝ)|)
          (fun u _ => abs_nonneg _) (Finset.mem_univ t)
      dsimp [D]
      linarith [le_abs_self (v t : ℝ)]
    have ht' := mul_le_mul_of_nonneg_left ht he.le
    have hb : e*D = base := div_mul_cancel₀ _ hpD.ne'
    dsimp [a]
    linarith
  · intro x hx
    have hs : (∑ t : Fin p, intervalBoxMatrix p q n t x * a t) =
        (∑ t : Fin p, intervalBoxMatrix p q n t x) * base -
          e * ∑ t : Fin p, intervalBoxMatrix p q n t x * (v t : ℝ) := by
      simp only [a,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hs,boxMatrix_col_sum hp,hv,hz x hx]
    simp [base,hq'.ne']
  · have hs : (∑ t : Fin p, a t) = (p : ℝ)*base - e*(∑ t : Fin p, (v t : ℝ)) := by
      simp [a,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [hs]
    change (p : ℝ)/((q : ℝ)^n) - _ < _
    exact sub_lt_self _ (mul_pos he hvpos)

#print axioms strict_box_sum_weights

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
