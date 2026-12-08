import Publication.NativeFiveHalves.Cycle37CyclicPolynomial

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

abbrev NativeAlgebra (p : ℕ) := AddMonoidAlgebra ℚ (ZMod p)

noncomputable def nativeShift (p : ℕ) : NativeAlgebra p := AddMonoidAlgebra.single 1 1

theorem nativeShift_pow (p j : ℕ) :
    nativeShift p ^ j = AddMonoidAlgebra.single (j : ZMod p) 1 := by
  induction j with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ j ih =>
      rw [pow_succ,ih,nativeShift,AddMonoidAlgebra.single_mul_single,Nat.cast_succ,mul_one]

theorem nativeShift_period_iff (p j : ℕ) :
    nativeShift p ^ j = 1 ↔ p ∣ j := by
  rw [nativeShift_pow, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have hc := congrArg (fun a : NativeAlgebra p => a.coeff (j : ZMod p)) h
    by_contra hn
    simp [AddMonoidAlgebra.one_def,hn] at hc
  · intro h
    simp [h,AddMonoidAlgebra.one_def]

theorem quotient_shift_order {p : ℕ} (hp : 0 < p) (q : ℕ) :
    addOrderOf (q : ZMod p) = p / Nat.gcd p q :=
  ZMod.addOrderOf_coe q hp.ne'

theorem quotient_shift_period (p q : ℕ) (hp : 0 < p) :
    (nativeShift p ^ q) ^ (p / Nat.gcd p q) = 1 := by
  rw [← pow_mul,nativeShift_pow,Nat.cast_mul,← nsmul_eq_mul',← quotient_shift_order hp q,
    addOrderOf_nsmul_eq_zero]
  rfl

noncomputable def reciprocal (p n : ℕ) : NativeAlgebra p :=
  algebraMap ℚ (NativeAlgebra p) (n : ℚ)⁻¹

private theorem reciprocal_mul_nat (p n : ℕ) (hn : 0 < n) :
    reciprocal p n * (n : NativeAlgebra p) = 1 := by
  rw [reciprocal, ← map_natCast (algebraMap ℚ (NativeAlgebra p)), ← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'),map_one]

noncomputable def nativeInterval (p q : ℕ) : NativeAlgebra p := series (nativeShift p) q

noncomputable def nativeCorrection (p q : ℕ) : NativeAlgebra p :=
  correction (nativeShift p) p q (p / Nat.gcd p q) (reciprocal p p) (reciprocal p q)
    (reciprocal p (p / Nat.gcd p q))

noncomputable def nativeProjection (p q : ℕ) : NativeAlgebra p :=
  balancedProjection (nativeShift p) p q (p / Nat.gcd p q) (reciprocal p p)
    (reciprocal p (p / Nat.gcd p q))

theorem native_interval_power_correction {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 0 < n) :
    nativeInterval p q ^ n * nativeCorrection p q ^ n = nativeProjection p q := by
  have hP : 0 < p / Nat.gcd p q :=
    Nat.div_pos (Nat.gcd_le_left q hp) (Nat.gcd_pos_of_pos_left q hp)
  exact power_mul_correction _ _ _ _ _ _ _ _
    (reciprocal_mul_nat p p hp) (reciprocal_mul_nat p q hq) (reciprocal_mul_nat p _ hP)
    ((nativeShift_period_iff p p).mpr (dvd_refl p)) (quotient_shift_period p q hp) hn

/-- Read the group-algebra coefficients on the literal native Fin labels. -/
def nativeRead {p : ℕ} (a : NativeAlgebra p) (x : Fin p) : ℚ :=
  a.coeff (x.val : ZMod p)

theorem nativeLabelEquiv_apply {p : ℕ} [NeZero p] (i : Fin p) :
    ZMod.finEquiv p i = (i.val : ZMod p) := by
  have h : (ZMod.finEquiv p i).val = i.val := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => rfl
  rw [← h, ZMod.natCast_zmod_val]

theorem nativeRead_shift {p : ℕ} [NeZero p] (a : NativeAlgebra p) (j : ℕ) (x : Fin p) :
    nativeRead (nativeShift p ^ j * a) x =
      nativeRead a ((ZMod.finEquiv p).symm ((x.val : ZMod p) - j)) := by
  rw [nativeShift_pow]
  unfold nativeRead
  rw [AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  have h (b : ZMod p) : (((ZMod.finEquiv p).symm b).val : ZMod p) = b := by
    simpa only [nativeLabelEquiv_apply] using (ZMod.finEquiv p).apply_symm_apply b
  rw [h,sub_eq_add_neg, add_comm (-(j : ZMod p))]

#print axioms native_interval_power_correction
#print axioms nativeRead_shift

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
