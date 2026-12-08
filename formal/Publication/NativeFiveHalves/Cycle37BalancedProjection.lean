import Publication.NativeFiveHalves.Cycle37NativeOrbits
import Publication.NativeFiveHalves.Cycle37BoxMatrixBridge

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

noncomputable def nativeDemand {p : ℕ} (w : Fin p → ℚ) : NativeAlgebra p :=
  ∑ x : Fin p, AddMonoidAlgebra.single (x.val : ZMod p) (w x)

theorem nativeRead_demand {p : ℕ} [NeZero p] (w : Fin p → ℚ) (x : Fin p) :
    nativeRead (nativeDemand w) x = w x := by
  classical
  have hi (y : Fin p) : (y.val : ZMod p) = (x.val : ZMod p) ↔ y = x := by
    rw [← nativeLabelEquiv_apply, ← nativeLabelEquiv_apply]
    exact (ZMod.finEquiv p).injective.eq_iff
  simp only [nativeRead,nativeDemand,AddMonoidAlgebra.coeff_sum,Finset.sum_apply',
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,hi,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem read_reciprocal_mul {p : ℕ} (N : ℕ) (a : NativeAlgebra p) (x : Fin p) :
    nativeRead (reciprocal p N * a) x = (N : ℚ)⁻¹ * nativeRead a x := by
  change (AddMonoidAlgebra.single 0 ((N : ℚ)⁻¹) * a).coeff _ = _
  simp [nativeRead]

private theorem read_average_sum {p : ℕ} [NeZero p] (q N : ℕ)
    (a : NativeAlgebra p) (x : Fin p) :
    nativeRead (average (nativeShift p ^ q) N (reciprocal p N) * a) x =
      (N : ℚ)⁻¹ * ∑ j : Fin N,
        nativeRead a ((ZMod.finEquiv p).symm ((x.val : ZMod p) - (j.val*q : ℕ))) := by
  unfold average
  rw [mul_assoc, read_reciprocal_mul,series,Finset.sum_mul]
  congr 1
  unfold nativeRead
  simp only [AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    a.coeff (((ZMod.finEquiv p).symm ((x.val : ZMod p) - (j*q : ℕ))).val : ZMod p))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul,mul_comm q j]
  exact nativeRead_shift a (j*q) x

theorem read_orbit_average {p : ℕ} [NeZero p] (q : ℕ)
    (a : NativeAlgebra p) (x : Fin p) :
    nativeRead (average (nativeShift p ^ q) (p/Nat.gcd p q)
      (reciprocal p (p/Nat.gcd p q)) * a) x =
      (((p/Nat.gcd p q : ℕ) : ℚ)⁻¹) * ∑ y : GcdClass q x, nativeRead a y.val := by
  rw [read_average_sum]
  congr 1
  apply Fintype.sum_equiv (nativeOrbitEquiv q x)
  intro j
  simp [nativeOrbitEquiv_val,orbitLabel,Nat.cast_mul]

theorem read_global_average {p : ℕ} [NeZero p] (a : NativeAlgebra p) (x : Fin p) :
    nativeRead (average (nativeShift p) p (reciprocal p p) * a) x =
      (p : ℚ)⁻¹ * ∑ y : Fin p, nativeRead a y := by
  have h := read_orbit_average 1 a x
  simp only [pow_one,Nat.gcd_one_right,Nat.div_one] at h
  rw [h]
  congr 1
  let e : GcdClass 1 x ≃ Fin p :=
    ⟨Subtype.val,fun y => ⟨y,by
      change y.val % Nat.gcd p 1 = x.val % Nat.gcd p 1
      rw [Nat.gcd_one_right, Nat.mod_one, Nat.mod_one]⟩,fun y => Subtype.ext rfl,fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def BalancedDemand {p : ℕ} (q : ℕ) (w : Fin p → ℚ) : Prop :=
  ∀ x : Fin p, (((p/Nat.gcd p q : ℕ) : ℚ)⁻¹ * ∑ y : GcdClass q x, w y.val) =
    (p : ℚ)⁻¹ * ∑ y : Fin p, w y

theorem read_projection_demand {p : ℕ} [NeZero p] {q : ℕ} {w : Fin p → ℚ}
    (h : BalancedDemand q w) (x : Fin p) :
    nativeRead (nativeProjection p q * nativeDemand w) x = w x := by
  unfold nativeProjection balancedProjection
  rw [add_mul,sub_mul,one_mul]
  simp only [nativeRead,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply]
  change nativeRead (nativeDemand w) x -
    nativeRead (average (nativeShift p ^ q) (p/Nat.gcd p q) (reciprocal p (p/Nat.gcd p q)) *
      nativeDemand w) x +
    nativeRead (average (nativeShift p) p (reciprocal p p) * nativeDemand w) x = _
  rw [read_orbit_average,read_global_average]
  simp only [nativeRead_demand,h x,sub_add_cancel]

theorem balanced_native_box_solution {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (w : Fin p → ℚ) (hw : BalancedDemand q w) :
    ∃ v : Fin p → ℚ, ∀ x : Fin p,
      (∑ t : Fin p, intervalBoxMatrix p q n t x * (v t : ℝ)) = (w x : ℝ) := by
  let : NeZero p := ⟨hp.ne'⟩
  let a := nativeCorrection p q ^ n * nativeDemand w
  refine ⟨nativeRead a,?_⟩
  intro x
  rw [← nativeBoxMatrix_acts (n := n) a]
  dsimp only [a]
  rw [← mul_assoc,native_interval_power_correction hp hq hn,read_projection_demand hw]

#print axioms balanced_native_box_solution

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
