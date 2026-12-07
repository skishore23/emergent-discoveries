import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Group

namespace RingReturn

open Equiv Classical

variable {A : Type} [Finite A]

private theorem exists_return (p : Perm A) (active : A → Prop) (x : Subtype active) :
    ∃ k : Nat, 0 < k ∧ active ((p ^ k) x.val) := by
  obtain ⟨k, pos, hk⟩ := (isOfFinOrder_of_finite p).exists_pow_eq_one
  exact ⟨k, pos, by simpa [hk] using x.property⟩

noncomputable def period (p : Perm A) (active : A → Prop) (x : Subtype active) : Nat :=
  Nat.find (exists_return p active x)

theorem period_pos (p : Perm A) (active : A → Prop) (x : Subtype active) :
    0 < period p active x := (Nat.find_spec (exists_return p active x)).1

theorem period_active (p : Perm A) (active : A → Prop) (x : Subtype active) :
    active ((p ^ period p active x) x.val) := (Nat.find_spec (exists_return p active x)).2

theorem period_min (p : Perm A) (active : A → Prop) (x : Subtype active)
    {k : Nat} (pos : 0 < k) (atReturn : active ((p ^ k) x.val)) : period p active x ≤ k :=
  Nat.find_min' (exists_return p active x) ⟨pos, atReturn⟩

theorem period_inactive (p : Perm A) (active : A → Prop) (x : Subtype active)
    {k : Nat} (pos : 0 < k) (before : k < period p active x) :
    ¬ active ((p ^ k) x.val) := fun h => (Nat.not_le_of_lt before) (period_min p active x pos h)

private noncomputable def next (p : Perm A) (active : A → Prop) (x : Subtype active) :
    Subtype active :=
  ⟨(p ^ period p active x) x.val, period_active p active x⟩

private theorem next_injective (p : Perm A) (active : A → Prop) :
    Function.Injective (next p active) := by
  have ordered (x y : Subtype active) (h : next p active x = next p active y)
      (le : period p active y ≤ period p active x) : x = y := by
    let i := period p active x
    let j := period p active y
    have equal : (p ^ i) x.val = (p ^ j) y.val := congrArg Subtype.val h
    have start : (p ^ (i - j)) x.val = y.val := by
      apply (p ^ j).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le le]
      exact equal
    have pos := period_pos p active y
    by_cases e : i = j
    · exact Subtype.ext (by simpa [e] using start)
    · have low : 0 < i - j := by omega
      have high : i - j < i := by omega
      exact (period_inactive p active x low high (start ▸ y.property)).elim
  intro x y h
  rcases Nat.le_total (period p active y) (period p active x) with le | le
  · exact ordered x y h le
  · exact (ordered y x h.symm le).symm

/-- The permutation induced by following the original successor until the
next occurrence of an active vertex. -/
noncomputable def compress (p : Perm A) (active : A → Prop) : Perm (Subtype active) :=
  Equiv.ofBijective (next p active) (Finite.injective_iff_bijective.mp (next_injective p active))

theorem compress_apply (p : Perm A) (active : A → Prop) (x : Subtype active) :
    (compress p active x).val = (p ^ period p active x) x.val := rfl

theorem label_after_compress {B : Type} (p : Perm A) (active : A → Prop)
    (label : A → B) (constant : ∀ x, ¬ active x → label (p x) = label x) (x : Subtype active) :
    label (compress p active x).val = label (p x.val) := by
  have following (k : Nat) (pos : 0 < k) (before : k ≤ period p active x) :
      label ((p ^ k) x.val) = label (p x.val) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases first : k = 0
      · simp [first]
      · rw [pow_succ', Perm.mul_apply,
          constant _ (period_inactive p active x (by omega) (by omega))]
        exact ih (by omega) (by omega)
  rw [compress_apply]
  exact following _ (period_pos p active x) le_rfl

theorem sameCycle_compress (p : Perm A) (active : A → Prop) (x y : Subtype active) :
    (compress p active).SameCycle x y ↔ p.SameCycle x.val y.val := by
  constructor
  · intro orbit
    obtain ⟨k, rfl⟩ := orbit.exists_nat_pow_eq
    clear orbit
    induction k with
    | zero => exact Perm.SameCycle.refl p x.val
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, compress_apply]
      exact ih.trans (Perm.SameCycle.rfl.pow_right (n := period p active _))
  · intro orbit
    obtain ⟨k, eq⟩ := orbit.exists_nat_pow_eq
    clear orbit
    revert x y
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y eq
      by_cases zero : k = 0
      · subst k
        have same : x = y := Subtype.ext (by simpa using eq)
        exact same ▸ Perm.SameCycle.rfl
      · let r := period p active x
        have pos : 0 < r := period_pos p active x
        have le : r ≤ k := period_min p active x (by omega) (eq.symm ▸ y.property)
        have tail : (p ^ (k - r)) (compress p active x).val = y.val := by
          rw [compress_apply, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel le]
          exact eq
        have remaining : k - r < k := by omega
        exact (Perm.SameCycle.rfl.pow_right (n := 1)).trans (ih _ remaining _ _ tail)

theorem compress_mul_supported (p q : Perm A) (active : A → Prop)
    (fixed : ∀ x, ¬ active x → q x = x)
    (closed : ∀ x, active (q x) ↔ active x) :
    compress (p * q) active = compress p active * q.subtypePerm closed := by
  classical
  apply Equiv.ext
  intro x
  apply Subtype.ext
  let y := q.subtypePerm closed x
  let r := period p active y
  have pos : 0 < r := period_pos p active y
  have path (k : Nat) (hk : 0 < k) (bound : k ≤ r) :
      ((p * q) ^ k) x.val = (p ^ k) y.val := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [y, Perm.mul_apply]
      | succ k =>
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega) (by omega)]
        rw [fixed _ (period_inactive p active y (by omega) (by omega))]
        exact (congrArg (fun f : Perm A => f y.val) (pow_succ' p (k + 1))).symm
  have atR : active (((p * q) ^ r) x.val) := by
    rw [path r pos le_rfl]
    exact period_active p active y
  have upper := period_min (p * q) active x pos atR
  have lower : r ≤ period (p * q) active x := by
    apply period_min p active y (period_pos (p * q) active x)
    rw [← path _ (period_pos (p * q) active x) upper]
    exact period_active (p * q) active x
  rw [Perm.mul_apply, compress_apply, compress_apply]
  change ((p * q) ^ period (p * q) active x) x.val = (p ^ r) y.val
  rw [le_antisymm upper lower, path r pos le_rfl]

omit [Finite A] in
theorem square_preserves (p : Perm A) (left : A → Prop)
    (alternating : ∀ x, left (p x) ↔ ¬ left x) (x : A) :
    left ((p ^ 2) x) ↔ left x := by
  rw [pow_succ', pow_one, Perm.mul_apply, alternating, alternating, not_not]

noncomputable def twoStep (p : Perm A) (left : A → Prop)
    (alternating : ∀ x, left (p x) ↔ ¬ left x) : Perm (Subtype left) :=
  (p ^ 2).subtypePerm (square_preserves p left alternating)

omit [Finite A] in
theorem twoStep_pow_apply (p : Perm A) (left : A → Prop)
    (alternating : ∀ x, left (p x) ↔ ¬ left x) (k : Nat) (x : Subtype left) :
    ((twoStep p left alternating ^ k) x).val = (p ^ (2 * k)) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change (p ^ 2) (((twoStep p left alternating ^ k) x).val) = _
    rw [ih, ← Perm.mul_apply, ← pow_add, Nat.mul_succ, Nat.add_comm 2]

theorem sameCycle_twoStep (p : Perm A) (left : A → Prop)
    (alternating : ∀ x, left (p x) ↔ ¬ left x) (x y : Subtype left) :
    (twoStep p left alternating).SameCycle x y ↔ p.SameCycle x.val y.val := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨Int.ofNat (2 * k), by
      change (p ^ ((2 * k : Nat) : Int)) x.val = y.val
      rw [zpow_natCast]
      simpa [twoStep_pow_apply] using congrArg Subtype.val hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    by_cases even : k % 2 = 0
    · have exponent : 2 * (k / 2) = k := by omega
      have result : (twoStep p left alternating ^ (k / 2)) x = y :=
        Subtype.ext (by rw [twoStep_pow_apply, exponent, hk])
      exact ⟨Int.ofNat (k / 2), by
        change (twoStep p left alternating ^ ((k / 2 : Nat) : Int)) x = y
        rw [zpow_natCast]
        exact result⟩
    · have exponent : k = 2 * (k / 2) + 1 := by omega
      have inside : left ((p ^ (2 * (k / 2))) x.val) := by
        rw [← twoStep_pow_apply p left alternating]
        exact ((twoStep p left alternating ^ (k / 2)) x).property
      have outside : ¬ left ((p ^ k) x.val) := by
        rw [exponent, pow_succ', Perm.mul_apply, alternating]
        exact not_not_intro inside
      exact (outside (hk.symm ▸ y.property)).elim

section AlternatingCoordinates

variable {B : Type}

def cross (leftToRight rightToLeft : Perm B) : Perm (B ⊕ B) where
  toFun
    | .inl x => .inr (leftToRight x)
    | .inr x => .inl (rightToLeft x)
  invFun
    | .inl x => .inr (rightToLeft.symm x)
    | .inr x => .inl (leftToRight.symm x)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

@[simp] theorem cross_left (f g : Perm B) (x : B) : cross f g (.inl x) = .inr (f x) := rfl
@[simp] theorem cross_right (f g : Perm B) (x : B) : cross f g (.inr x) = .inl (g x) := rfl

noncomputable def twoSides (p : Perm A) (onLeft : A → Prop)
    (alternating : ∀ x, onLeft (p x) ↔ ¬ onLeft x) :
    Subtype onLeft ⊕ Subtype onLeft ≃ A where
  toFun
    | .inl a => a.val
    | .inr a => p a.val
  invFun x :=
    if h : onLeft x then .inl ⟨x, h⟩
    else .inr ⟨p.symm x, Classical.not_not.mp ((alternating (p.symm x)).mpr.mt
      (by simpa only [p.apply_symm_apply] using h))⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.property]
    | inr a =>
      have right : ¬ onLeft (p a.val) := fun h => (alternating a.val).mp h a.property
      simp only [dite_eq_right right, Sum.inr.injEq]
      exact Subtype.ext (p.symm_apply_apply _)
  right_inv x := by
    by_cases h : onLeft x
    · simp [h]
    · simp [h]

omit [Finite A] in
@[simp] theorem twoSides_left (p : Perm A) (onLeft : A → Prop)
    (alternating : ∀ x, onLeft (p x) ↔ ¬ onLeft x) (x : Subtype onLeft) :
    twoSides p onLeft alternating (.inl x) = x.val := rfl

omit [Finite A] in
@[simp] theorem twoSides_right (p : Perm A) (onLeft : A → Prop)
    (alternating : ∀ x, onLeft (p x) ↔ ¬ onLeft x) (x : Subtype onLeft) :
    twoSides p onLeft alternating (.inr x) = p x.val := rfl

omit [Finite A] in
theorem alternating_in_twoSides (p : Perm A) (onLeft : A → Prop)
    (alternating : ∀ x, onLeft (p x) ↔ ¬ onLeft x) :
    (twoSides p onLeft alternating).permCongr (cross 1 (twoStep p onLeft alternating)) = p := by
  let e := twoSides p onLeft alternating
  apply Equiv.ext
  intro x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [Equiv.permCongr_apply, e.symm_apply_apply]
  cases x
  · rfl
  · change (p ^ 2) _ = p (p _)
    rw [pow_succ', pow_one, Perm.mul_apply]

theorem rewire_cross (s x y : Perm B) :
    cross 1 s * cross (s⁻¹ * x) y = Equiv.sumCongr x y := by
  apply Equiv.ext
  intro z
  cases z with
  | inl a =>
    change Sum.inl (s ((s⁻¹ * x) a)) = Sum.inl (x a)
    rw [← Perm.mul_apply, mul_inv_cancel_left]
  | inr a => rfl

theorem rewire_relative_square (s x y d : Perm B) (h : x * d⁻¹ * y = s) (a : B) :
    (cross (s⁻¹ * x) y ^ 2) (.inl a) = .inl (d a) := by
  have product : y * (s⁻¹ * x) = d := by
    rw [← h]
    group
  rw [pow_succ', pow_one, Perm.mul_apply, cross_left, cross_right, ← Perm.mul_apply, product]

theorem conjugated_factors (s d u v : Perm B) (factors : s * d = u * v)
    (fullU : ∀ a b, u.SameCycle a b) (fullV : ∀ a b, v.SameCycle a b) :
    ∃ x y : Perm B, x * d⁻¹ * y = s ∧
      (∀ a b, x.SameCycle a b) ∧ (∀ a b, y.SameCycle a b) := by
  refine ⟨u, d * v * d⁻¹, ?_, fullU, ?_⟩
  · calc
      u * d⁻¹ * (d * v * d⁻¹) = u * v * d⁻¹ := by group
      _ = s := by rw [← factors, mul_inv_cancel_right]
  · intro a b
    simpa using (fullV (d.symm a) (d.symm b)).conj (g := d)

theorem sum_left_orbit {C : Type} [Finite B] (x : Perm B) (y : Perm C)
    {a b : B} (h : x.SameCycle a b) :
    Perm.SameCycle (Equiv.sumCongr x y) (.inl a) (.inl b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have maps (k : Nat) : ((Equiv.sumCongr x y : Perm (B ⊕ C)) ^ k) (.inl a) = Sum.inl ((x ^ k) a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl
  exact ⟨k, by rw [zpow_natCast, maps, hk]⟩

theorem sum_right_orbit {C : Type} [Finite C] (x : Perm B) (y : Perm C)
    {a b : C} (h : y.SameCycle a b) :
    Perm.SameCycle (Equiv.sumCongr x y) (.inr a) (.inr b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have maps (k : Nat) : ((Equiv.sumCongr x y : Perm (B ⊕ C)) ^ k) (.inr a) = Sum.inr ((y ^ k) a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl
  exact ⟨k, by rw [zpow_natCast, maps, hk]⟩

theorem cross_even [Finite B] (f g : Perm B) (a : B) (k : Nat) :
    (cross f g ^ (2 * k)) (.inl a) = .inl (((g * f) ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, pow_add, Perm.mul_apply, ih]
    rw [pow_succ', pow_one, Perm.mul_apply, cross_left, cross_right, pow_succ', Perm.mul_apply]
    rfl

theorem cross_left_sameCycle [Finite B] (f g : Perm B) (a b : B) :
    (cross f g).SameCycle (.inl a) (.inl b) ↔ (g * f).SameCycle a b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    by_cases even : k % 2 = 0
    · have exponent : 2 * (k / 2) = k := by omega
      refine ⟨(Int.ofNat (k / 2)), ?_⟩
      change ((g * f) ^ ((k / 2 : Nat) : Int)) a = b
      rw [zpow_natCast]
      have shifted : (cross f g ^ (2 * (k / 2))) (.inl a) = .inl b := by
        rw [exponent]
        exact hk
      exact Sum.inl.inj ((cross_even f g a (k / 2)).symm.trans shifted)
    · have exponent : k = 2 * (k / 2) + 1 := by omega
      have impossible : Sum.inr (f (((g * f) ^ (k / 2)) a)) = Sum.inl b := by
        conv_rhs => rw [← hk, exponent, pow_succ', Perm.mul_apply, cross_even, cross_left]
      cases impossible
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    refine ⟨Int.ofNat (2 * k), ?_⟩
    change (cross f g ^ ((2 * k : Nat) : Int)) (.inl a) = Sum.inl b
    rw [zpow_natCast, cross_even, hk]

theorem ofSubtype_sameCycle (active : A → Prop) [DecidablePred active]
    (p : Perm (Subtype active)) (a b : Subtype active) :
    (Perm.ofSubtype p).SameCycle a.val b.val ↔ p.SameCycle a b := by
  have power (k : Nat) : (Perm.ofSubtype p ^ k) a.val = ((p ^ k) a).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Perm.ofSubtype_apply_of_mem p ((p ^ k) a).property,
        pow_succ', Perm.mul_apply]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast]; exact Subtype.ext ((power k).symm.trans hk)⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, power, hk]⟩

omit [Finite A] in
theorem sameCycle_congr (e : A ≃ B) (p : Perm A) (x y : A) :
    (e.permCongr p).SameCycle (e x) (e y) ↔ p.SameCycle x y := by
  have power (k : ℤ) : (e.permCongr p ^ k) (e x) = e ((p ^ k) x) := by
    change (e.permCongrHom p ^ k) (e x) = _
    rw [← map_zpow]
    simp
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, e.injective ((power k).symm.trans hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (power k).trans (congrArg e hk)⟩

end AlternatingCoordinates

end RingReturn

#print axioms RingReturn.sameCycle_compress
#print axioms RingReturn.compress_mul_supported
#print axioms RingReturn.label_after_compress
#print axioms RingReturn.sameCycle_twoStep
#print axioms RingReturn.alternating_in_twoSides
#print axioms RingReturn.rewire_cross
#print axioms RingReturn.rewire_relative_square
#print axioms RingReturn.conjugated_factors
#print axioms RingReturn.sameCycle_congr
#print axioms RingReturn.cross_left_sameCycle
#print axioms RingReturn.ofSubtype_sameCycle
