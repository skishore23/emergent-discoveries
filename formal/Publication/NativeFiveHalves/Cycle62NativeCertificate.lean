import Publication.NativeFiveHalves.Cycle62SignedInverse
import Publication.NativeFiveHalves.Cycle39NativeSumMultiplicity

namespace Emergent.BoundedFanIn.FiveHalvesCertificate

open NativeSumDeletion
open NativeSumDeletion.CyclicPolynomial (nativeLabelEquiv_apply)
open SumDeletionProof (inPair smallConf)

def residueWeight (n : ℕ) (j s : ZMod 5) : ℕ := (signed n j - signed n (j-s)).toNat

def wordWeight {n : ℕ} (j : ZMod 5) (u : Fin n → Fin 5) : ℕ :=
  residueWeight n j ((ZMod.finEquiv 5) (nativeWordSum u))

private theorem residue_cast {n : ℕ} {j : ZMod 5}
    (hj : ∀ t, signed n t ≤ signed n j) (s : ZMod 5) :
    (residueWeight n j s : ℤ) = signed n j - signed n (j-s) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (hj _))

private theorem wordSum_eq {n : ℕ} (u : Fin n → Fin 5) :
    (ZMod.finEquiv 5) (nativeWordSum u) = ∑ i, ((u i).val : ZMod 5) := by
  rw [nativeLabelEquiv_apply,nativeWordSum_cast]

theorem residue_mass_balance {n : ℕ} {j : ZMod 5} (hj : ∀ t, signed n t ≤ signed n j) :
    (2 : ℤ)^n * (∑ s : ZMod 5, (residueWeight n j s : ℤ)) =
      5 * (2^n * signed n j - constant n) - 1 := by
  simp_rw [residue_cast hj,Finset.sum_sub_distrib]
  let e : ZMod 5 ≃ ZMod 5 :=
    ⟨fun s => j-s, fun s => j-s, fun s => sub_sub_cancel j s, fun s => sub_sub_cancel j s⟩
  have hshift : ∑ s : ZMod 5, signed n (j-s) = ∑ s : ZMod 5, signed n s :=
    e.sum_comp _
  rw [hshift]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
  rw [mul_sub,sum_signed_balance]
  ring

def pairLabel (a : Fin 5) (o : Fin 2) : Fin 5 :=
  ⟨(a.val+o.val)%5, Nat.mod_lt _ (by decide)⟩

private theorem pair_cast (a : Fin 5) (o : Fin 2) :
    ((pairLabel a o).val : ZMod 5) = (a.val : ZMod 5) + o.val := by
  simp [pairLabel,Nat.cast_add]

private def pairEquiv (a : Fin 5) : Fin 2 ≃ {x : Fin 5 // inPair a x} where
  toFun o := ⟨pairLabel a o,(by decide : ∀ a o, inPair a (pairLabel a o)) a o⟩
  invFun x := if x.val = a then 0 else 1
  left_inv o := (by decide : ∀ a o : _, (if pairLabel a o = a then (0:Fin 2) else 1) = o) a o
  right_inv x := Subtype.ext ((by decide : ∀ a x : Fin 5, inPair a x →
    pairLabel a (if x = a then 0 else 1) = x) a x.val x.property)

private def boxEquiv {n : ℕ} (t : Fin n → Fin 5) :
    (Fin n → Fin 2) ≃ {x : Fin n → Fin 5 // ∀ i, inPair (t i) (x i)} where
  toFun o := ⟨fun i => pairLabel (t i) (o i), fun i => (pairEquiv (t i) (o i)).property⟩
  invFun x i := (pairEquiv (t i)).symm ⟨x.val i, x.property i⟩
  left_inv o := funext fun i => (pairEquiv (t i)).symm_apply_apply (o i)
  right_inv x := Subtype.ext (funext fun i =>
    congrArg Subtype.val ((pairEquiv (t i)).apply_symm_apply ⟨x.val i,x.property i⟩))

theorem box_mass {n : ℕ} {j : ZMod 5} (hj : ∀ t, signed n t ≤ signed n j)
    (t : Fin n → Fin 5) :
    (∑ x : {x : Fin n → Fin 5 // ∀ i, inPair (t i) (x i)}, (wordWeight j x.val : ℤ)) =
      2^n * signed n j - constant n - delta (j - ∑ i, ((t i).val : ZMod 5)) := by
  classical
  rw [← (boxEquiv t).sum_comp]
  simp only [wordWeight,residue_cast hj,wordSum_eq,boxEquiv,Equiv.coe_fn_mk, pair_cast,
    Finset.sum_add_distrib, ← sub_sub]
  rw [Finset.sum_sub_distrib, ← offset_sum_words, inverse_identity]
  simp
  ring

theorem native_mass {n : ℕ} (hn : 0 < n) (j : ZMod 5) :
    (∑ x : Fin n → Fin 5, wordWeight j x) = 5^(n-1) * ∑ s : ZMod 5, residueWeight n j s := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  calc
    _ = ∑ v : Fin 5 × (Fin k → Fin 5), residueWeight (k+1) j ((ZMod.finEquiv 5) v.1) :=
      Fintype.sum_equiv (nativeSumPivotEquiv 5 k) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [← Finset.mul_sum]
      exact (ZMod.finEquiv 5).toEquiv.sum_comp _

#print axioms residue_mass_balance
#print axioms box_mass
#print axioms native_mass

end Emergent.BoundedFanIn.FiveHalvesCertificate
