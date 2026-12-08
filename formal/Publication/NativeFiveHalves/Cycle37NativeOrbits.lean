import Publication.NativeFiveHalves.Cycle37NativeCyclicAlgebra

open scoped BigOperators

namespace Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial

abbrev GcdClass {p : ℕ} (q : ℕ) (x : Fin p) :=
  {y : Fin p // y.val % Nat.gcd p q = x.val % Nat.gcd p q}

private noncomputable def digitClassEquiv {p : ℕ} (hp : 0 < p) (q : ℕ) (x : Fin p) :
    Fin (p / Nat.gcd p q) ≃ GcdClass q x := by
  let g := Nat.gcd p q
  let P := p/g
  let r := x.val%g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hp' : g*P=p := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left p q))
  have hr : r < g := Nat.mod_lt _ hg
  let f (i : Fin P) : GcdClass q x := ⟨⟨g*i.val+r,by
    have hi := Nat.mul_le_mul_left g i.isLt
    change g*(i.val+1) ≤ g*P at hi
    rw [Nat.mul_add,mul_one,hp'] at hi
    omega⟩,by
    change (g*i.val+r)%g = r
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt hr]⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j he
    have hh := congrArg (fun y : GcdClass q x => y.val.val) he
    change g*i.val+r = g*j.val+r at hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hg (Nat.add_right_cancel hh))
  · intro y
    have hy : y.val.val/g < P := (Nat.div_lt_iff_lt_mul hg).mpr
      (by rw [Nat.mul_comm P g,hp']; exact y.val.isLt)
    refine ⟨⟨y.val.val/g,hy⟩, Subtype.ext (Fin.ext ?_)⟩
    change g*(y.val.val/g)+r = y.val.val
    have he : y.val.val % g = r := y.property
    exact (congrArg (fun z => g*(y.val.val/g) + z) he.symm).trans (Nat.div_add_mod _ _)

noncomputable def orbitLabel {p : ℕ} [NeZero p] (q : ℕ) (x : Fin p)
    (j : Fin (p / Nat.gcd p q)) : Fin p :=
  (ZMod.finEquiv p).symm ((x.val : ZMod p) - (j.val : ZMod p)*(q : ZMod p))

theorem orbitLabel_cast {p : ℕ} [NeZero p] (q : ℕ) (x : Fin p)
    (j : Fin (p / Nat.gcd p q)) :
    ((orbitLabel q x j).val : ZMod p) =
      (x.val : ZMod p) - (j.val : ZMod p)*(q : ZMod p) := by
  simpa only [orbitLabel, ← nativeLabelEquiv_apply] using
    (ZMod.finEquiv p).apply_symm_apply ((x.val : ZMod p) - (j.val : ZMod p)*(q : ZMod p))

theorem orbitLabel_sameClass {p : ℕ} [NeZero p] (q : ℕ) (x : Fin p)
    (j : Fin (p / Nat.gcd p q)) :
    (orbitLabel q x j).val % Nat.gcd p q = x.val % Nat.gcd p q := by
  have he : ((orbitLabel q x j).val+j.val*q : ℕ) % p = x.val % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    push_cast
    rw [orbitLabel_cast,sub_add_cancel]
  have hm := congrArg (· % Nat.gcd p q) he
  simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left p q)] at hm
  rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.gcd_dvd_right p q) _),
    add_zero,Nat.mod_mod] at hm

theorem orbitLabel_injective {p : ℕ} [NeZero p] (q : ℕ) (x : Fin p) :
    Function.Injective (orbitLabel q x) := by
  intro i j he
  have hh := congrArg (fun y : Fin p => (y.val : ZMod p)) he
  simp only [orbitLabel_cast] at hh
  have ht : (i.val : ZMod p)*(q : ZMod p) = (j.val : ZMod p)*(q : ZMod p) := by
    exact sub_right_injective hh
  have hs : i.val • (q : ZMod p) = j.val • (q : ZMod p) := by simpa [nsmul_eq_mul] using ht
  have ho := quotient_shift_order (NeZero.pos p) q
  have hv : orderOf (Multiplicative.ofAdd (q : ZMod p)) = p / Nat.gcd p q :=
    (orderOf_ofAdd_eq_addOrderOf _).trans ho
  apply Fin.ext
  have hi : i.val ∈ Set.Iio (orderOf (Multiplicative.ofAdd (q : ZMod p))) := by
    change i.val < _
    rw [hv]
    exact i.isLt
  have hj : j.val ∈ Set.Iio (orderOf (Multiplicative.ofAdd (q : ZMod p))) := by
    change j.val < _
    rw [hv]
    exact j.isLt
  exact pow_injOn_Iio_orderOf hi hj (congrArg Multiplicative.ofAdd hs)

noncomputable def nativeOrbitEquiv {p : ℕ} [NeZero p] (q : ℕ) (x : Fin p) :
    Fin (p / Nat.gcd p q) ≃ GcdClass q x := by
  let f (i : Fin (p / Nat.gcd p q)) : GcdClass q x :=
    ⟨orbitLabel q x i,orbitLabel_sameClass q x i⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => orbitLabel_injective q x (congrArg Subtype.val h),?_⟩
  intro y
  let e := digitClassEquiv (NeZero.pos p) q x
  have hi : Function.Injective (e.symm ∘ f) :=
    e.symm.injective.comp (fun _ _ h => orbitLabel_injective q x (congrArg Subtype.val h))
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp hi) (e.symm y)
  exact ⟨i,e.symm.injective hi⟩

theorem nativeOrbitEquiv_val {p : ℕ} [NeZero p] (q : ℕ) (x : Fin p)
    (i : Fin (p / Nat.gcd p q)) :
    (nativeOrbitEquiv q x i).val = orbitLabel q x i := rfl

#print axioms nativeOrbitEquiv_val

end Emergent.BoundedFanIn.NativeSumDeletion.CyclicPolynomial
