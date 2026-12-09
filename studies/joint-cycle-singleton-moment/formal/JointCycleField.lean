import JointCycleSpec
import Mathlib.Tactic

namespace JointCycle

variable {K : Type*} [Field K] {t : ℕ} [Fact t.Prime]

theorem rowMap_zero (a : Alphabet K) : rowMap t a 0 = 0 := by
  simp [rowMap, zero_pow (Fact.out : t.Prime).ne_zero]

variable [Fintype K]

theorem localTable_good_iff {a y u : Alphabet K} (ha : Good t a) :
    localTable t a y = u ↔ rowMap t a u.val = y.val := by
  classical
  unfold localTable
  rw [dite_eq_left ha]
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    change (goodEquiv ha).symm y.val = u.val at hh
    rw [← hh]
    exact (goodEquiv ha).apply_symm_apply _
  · intro h
    apply Subtype.ext
    exact (goodEquiv ha).symm_apply_eq.mpr h.symm

theorem localTable_bad_val {a y : Alphabet K} (ha : ¬ Good t a) :
    (localTable t a y).val = a.val * y.val := by
  unfold localTable
  rw [dite_eq_right ha]

theorem localTable_row_injective (a : Alphabet K) : Function.Injective (localTable t a) := by
  intro y z h
  apply Subtype.ext
  by_cases ha : Good t a
  · exact ((localTable_good_iff ha).mp h).symm.trans ((localTable_good_iff ha).mp rfl)
  · exact mul_right_injective₀ a.property
      (by simpa only [localTable_bad_val ha] using congrArg Subtype.val h)

omit [Fintype K] in
theorem not_good_iff_kernel [CharP K t] (a : Alphabet K) :
    ¬ Good t a ↔ ∃ x : K, x ≠ 0 ∧ rowMap t a x = 0 := by
  classical
  constructor
  · intro hn
    obtain ⟨x, hx⟩ := not_forall.mp hn
    obtain ⟨y, hy⟩ := not_forall.mp hx
    have hxy : rowMap t a x = rowMap t a y ∧ x ≠ y := not_imp.mp hy
    refine ⟨x - y, sub_ne_zero.mpr hxy.2, ?_⟩
    unfold rowMap at *
    rw [sub_pow_char]
    linear_combination hxy.1
  · rintro ⟨x, hx, hzero⟩ h
    exact hx (h (hzero.trans (rowMap_zero a).symm))

omit [Fintype K] in
theorem kernel_nonzero_iff (a : Alphabet K) {x : K} (hx : x ≠ 0) :
    rowMap t a x = 0 ↔ a.val * x ^ (t - 1) = -1 := by
  have ht : t - 1 + 1 = t := Nat.sub_add_cancel (Fact.out : t.Prime).one_lt.le
  unfold rowMap
  conv_lhs => rw [← ht, pow_succ]
  have he : x + a.val * (x ^ (t - 1) * x) = (1 + a.val * x ^ (t - 1)) * x := by ring
  rw [he, mul_eq_zero, or_iff_left hx, add_eq_zero_iff_eq_neg]
  exact ⟨fun h => by simpa using congrArg Neg.neg h.symm, fun h => by rw [h, neg_neg]⟩

omit [Fintype K] in
/-- A bad row corresponds to a (t−1)-st power in the multiplicative group. -/
theorem badRows_equiv_powerRange [CharP K t] :
    Nonempty ({a : Alphabet K // ¬ Good t a} ≃ (powMonoidHom (t - 1) : Kˣ →* Kˣ).range) := by
  classical
  let P := (powMonoidHom (t - 1) : Kˣ →* Kˣ).range
  have hm (a : Alphabet K) :
      ¬ Good t a ↔ (- (Units.mk0 a.val a.property)⁻¹ : Kˣ) ∈ P := by
    rw [not_good_iff_kernel]
    constructor
    · rintro ⟨x, hx, hz⟩
      refine ⟨Units.mk0 x hx, Units.ext ?_⟩
      have he := (kernel_nonzero_iff a hx).mp hz
      change x ^ (t - 1) = -(a.val)⁻¹
      apply mul_left_cancel₀ a.property
      rw [he, mul_neg, mul_inv_cancel₀ a.property]
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.ne_zero, (kernel_nonzero_iff a x.ne_zero).mpr ?_⟩
      have he := congrArg Units.val hx
      change x.val ^ (t - 1) = -a.val⁻¹ at he
      rw [he, mul_neg, mul_inv_cancel₀ a.property]
  let e : Alphabet K ≃ Kˣ :=
    unitsEquivNeZero.symm.trans ((Equiv.inv Kˣ).trans (Equiv.neg Kˣ))
  exact ⟨e.subtypeEquiv fun a => hm a⟩

theorem card_alphabet : Nat.card (Alphabet K) = Fintype.card K - 1 := by
  rw [← Nat.card_congr (unitsEquivNeZero (G₀ := K)), Nat.card_units, Nat.card_eq_fintype_card]

theorem card_badRows [CharP K t] (hK : Fintype.card K = t ^ 3) :
    Nat.card {a : Alphabet K // ¬ Good t a} = (t ^ 3 - 1) / (t - 1) := by
  obtain ⟨e⟩ := badRows_equiv_powerRange (K := K) (t := t)
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card, hK]
  have hd : t - 1 ∣ t ^ 3 - 1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one t (show 1 ∣ 3 by decide)
  rw [Nat.gcd_eq_right hd]

end JointCycle
