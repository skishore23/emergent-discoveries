import Publication.NativeFiveHalves.Spec

namespace Emergent.BoundedFanIn.FiveHalvesCertificate

abbrev V := ZMod 5 → ℤ

def delta (t : ZMod 5) : ℤ := if t = 0 then 1 else 0

def step (f : V) (t : ZMod 5) : ℤ := -f (t-1) - f (t-3)

def signed : ℕ → V
  | 0 => delta
  | n+1 => step (signed n)

def offsetSum : ℕ → V → V
  | 0, f => f
  | n+1, f => fun t => offsetSum n f t + offsetSum n f (t-1)

def constant : ℕ → ℤ
  | 0 => 0
  | n+1 => -1 - 4 * constant n

theorem offset_step (n : ℕ) (f : V) (t : ZMod 5) :
    offsetSum n (step f) t = step (offsetSum n f) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [offsetSum, ih, step]
    have h : t-1-3 = t-3-1 := by ring
    rw [h]
    ring

theorem inverse_identity (n : ℕ) (t : ZMod 5) :
    offsetSum n (signed n) t = delta t + constant n := by
  induction n generalizing t with
  | zero => simp [offsetSum,signed,constant]
  | succ n ih =>
    simp only [offsetSum,signed,offset_step,step,ih,constant]
    have hh : -delta (t-1) - delta (t-3) + (-delta (t-1-1) - delta (t-1-3)) =
        delta t - 1 := by fin_cases t <;> decide
    linarith

theorem constant_parity (n : ℕ) : constant (n+1) % 2 = 1 := by
  simp only [constant]
  omega

private theorem sum_shift (f : V) : (∑ t : ZMod 5, f (t-1)) = ∑ t : ZMod 5, f t := by
  exact (Equiv.subRight (1 : ZMod 5)).sum_comp f

theorem sum_offset (n : ℕ) (f : V) :
    (∑ t : ZMod 5, offsetSum n f t) = 2^n * ∑ t : ZMod 5, f t := by
  induction n with
  | zero => simp [offsetSum]
  | succ n ih =>
    simp only [offsetSum, Finset.sum_add_distrib, sum_shift, ih, pow_succ]
    ring

theorem sum_signed_balance (n : ℕ) :
    2^n * (∑ t : ZMod 5, signed n t) = 1 + 5 * constant n := by
  rw [← sum_offset]
  simp [inverse_identity,Finset.sum_add_distrib,delta,ZMod.card]

theorem offset_sum_words (n : ℕ) (f : V) (t : ZMod 5) :
    offsetSum n f t =
      ∑ u : Fin n → Fin 2, f (t - ∑ i, ((u i).val : ZMod 5)) := by
  classical
  induction n generalizing t with
  | zero => simp [offsetSum]
  | succ n ih =>
    let e : (Fin (n+1) → Fin 2) ≃ Fin 2 × (Fin n → Fin 2) :=
      { toFun := fun u => (u 0, Fin.tail u)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail
        right_inv := fun p => Prod.ext rfl (by funext i; rfl) }
    rw [← e.symm.sum_comp]
    have hs (p : Fin 2 × (Fin n → Fin 2)) :
        (∑ i, (((e.symm p) i).val : ZMod 5)) =
          (p.1.val : ZMod 5) + ∑ i, ((p.2 i).val : ZMod 5) := by
      rw [Fin.sum_univ_succ]
      rfl
    simp only [Fintype.sum_prod_type,hs]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add,
      ← sub_sub, offsetSum, ih]

#print axioms inverse_identity
#print axioms constant_parity
#print axioms sum_signed_balance
#print axioms offset_sum_words

end Emergent.BoundedFanIn.FiveHalvesCertificate
