import SemilinearSquareSpec
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace SemilinearSquare

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

omit [Fintype K] in
theorem row_injective {m : ℕ} (a b : K → K) (e : K → Fin m)
    (ha : ∀ x, a x ≠ 0) (x : K) : Function.Injective (localTable a b e x) := by
  intro y z h
  exact (iterateFrobenius K 2 (e x).val).injective
    (mul_left_cancel₀ (ha x) (add_right_cancel h))

omit [Fintype K] in
/-- Two values at distinct arguments determine the coefficients at a fixed exponent. -/
theorem fixed_exponent_coefficients (r : ℕ) {x y a b c d : K} (hxy : x ≠ y)
    (hx : a * x ^ (2 ^ r) + b = c * x ^ (2 ^ r) + d)
    (hy : a * y ^ (2 ^ r) + b = c * y ^ (2 ^ r) + d) : a = c ∧ b = d := by
  have hp : x ^ (2 ^ r) ≠ y ^ (2 ^ r) :=
    fun h => hxy ((iterateFrobenius K 2 r).injective h)
  have h : (a - c) * (x ^ (2 ^ r) - y ^ (2 ^ r)) = 0 := by
    linear_combination hx - hy
  have hac := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hp))
  exact ⟨hac, by simpa [hac] using hx⟩

/-- In a finite cyclic group, the image of the k-th power map is the kernel of
raising to the group order divided by its gcd with k. -/
theorem power_range_eq_norm_kernel {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (k : ℕ) :
    (powMonoidHom k : G →* G).range =
      (powMonoidHom (Nat.card G / (Nat.card G).gcd k) : G →* G).ker := by
  let N := Nat.card G
  let g := N.gcd k
  have hg : g ∣ N := Nat.gcd_dvd_left _ _
  have hk : g ∣ k := Nat.gcd_dvd_right _ _
  have hN : (N / g) * g = N := Nat.div_mul_cancel hg
  have hn : N / g ∣ N := ⟨g, hN.symm⟩
  apply Subgroup.eq_of_le_of_card_ge
  · rintro x ⟨y, rfl⟩
    change (y ^ k) ^ (N / g) = 1
    rw [← pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (orderOf_dvd_natCard y).trans
    obtain ⟨w, hw⟩ := hk
    refine ⟨w, ?_⟩
    change k * (N / g) = N * w
    rw [hw]
    calc
      g * w * (N / g) = ((N / g) * g) * w := by ring
      _ = N * w := by rw [hN]
  · rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker]
    change N.gcd (N / g) ≤ N / g
    rw [Nat.gcd_comm, Nat.gcd_eq_left hn]

def normPower (m r : ℕ) : ℕ := (2 ^ m - 1) / (2 ^ (m.gcd r) - 1)

omit [CharP K 2] in
theorem units_gcd (m r : ℕ) (hK : Fintype.card K = 2 ^ m) :
    (Nat.card Kˣ).gcd (2 ^ r - 1) = 2 ^ (m.gcd r) - 1 := by
  rw [Nat.card_units, Nat.card_eq_fintype_card, hK, Nat.pow_sub_one_gcd_pow_sub_one]

omit [CharP K 2] in
theorem norm_one_iff_power {a : K} (ha : a ≠ 0) {m r : ℕ}
    (hK : Fintype.card K = 2 ^ m) :
    a ^ normPower m r = 1 ↔ ∃ y : K, y ≠ 0 ∧ y ^ (2 ^ r - 1) = a := by
  let a' := Units.mk0 a ha
  have hc : Nat.card Kˣ = 2 ^ m - 1 := by rw [Nat.card_units, Nat.card_eq_fintype_card, hK]
  have h := power_range_eq_norm_kernel (G := Kˣ) (2 ^ r - 1)
  rw [units_gcd m r hK, hc] at h
  change (powMonoidHom (2 ^ r - 1) : Kˣ →* Kˣ).range = (powMonoidHom (normPower m r)).ker at h
  constructor
  · intro hn
    have hx : a' ∈ (powMonoidHom (normPower m r) : Kˣ →* Kˣ).ker :=
      Units.ext (by simpa [a'] using hn)
    rw [← h] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, y.ne_zero, congrArg Units.val hy⟩
  · rintro ⟨y, hy, hya⟩
    have hx : a' ∈ (powMonoidHom (2 ^ r - 1) : Kˣ →* Kˣ).range :=
      ⟨Units.mk0 y hy, Units.ext hya⟩
    rw [h] at hx
    exact congrArg Units.val (MonoidHom.mem_ker.mp hx)

/-- The additive equation underlying the norm-one test for two semilinear maps. -/
def differences (r : ℕ) (a : K) : K →+ K where
  toFun y := y ^ (2 ^ r) - a * y
  map_zero' := by simp [zero_pow ((pow_ne_zero r (by decide)) : 2 ^ r ≠ 0)]
  map_add' x y := by simp [add_pow_char_pow, mul_add]; ring

theorem differences_injective_of_norm_ne_one {a : K} (ha : a ≠ 0) {m r : ℕ}
    (hK : Fintype.card K = 2 ^ m) (hn : a ^ normPower m r ≠ 1) :
    Function.Injective (differences r a) := by
  intro x z hx
  apply sub_eq_zero.mp
  have hz : differences r a (x - z) = 0 := by rw [map_sub, hx, sub_self]
  generalize x - z = y at hz ⊢
  by_contra hy0
  apply hn
  apply (norm_one_iff_power ha hK).mpr
  refine ⟨y, hy0, (mul_left_cancel₀ hy0 ?_)⟩
  change y ^ (2 ^ r) - a * y = 0 at hz
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ((pow_ne_zero r (by decide)) : 2 ^ r ≠ 0)), sub_eq_zero.mp hz, mul_comm]


omit [Fintype K] in
theorem differences_zero_iff {r : ℕ} {a y : K} (hy : y ≠ 0) :
    differences r a y = 0 ↔ y ^ (2 ^ r - 1) = a := by
  have hpos : 1 ≤ (2 : ℕ) ^ r := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  change y ^ (2 ^ r) - a * y = 0 ↔ _
  rw [sub_eq_zero, ← Nat.sub_add_cancel hpos, pow_succ, mul_left_inj' hy]
  simp

theorem card_differences_kernel {m r : ℕ} {a : K} (ha : a ≠ 0)
    (hK : Fintype.card K = 2 ^ m) (hn : a ^ normPower m r = 1) :
    Nat.card {y : K // differences r a y = 0} = 2 ^ (m.gcd r) := by
  classical
  obtain ⟨w, hw, hwa⟩ := (norm_one_iff_power ha hK).mp hn
  let k := 2 ^ r - 1
  let H := (powMonoidHom k : Kˣ →* Kˣ).ker
  have hH : Nat.card H = 2 ^ (m.gcd r) - 1 := by
    rw [IsCyclic.card_powMonoidHom_ker, units_gcd m r hK]
  let P := { y : K // differences r a y = 0 }
  let C := { y : P // (y : K) ≠ 0 }
  let C₀ := { y : P // (y : K) = 0 }
  let e : H ≃ C := Equiv.ofBijective (fun u => by
    have hu : (u.1.val : K) ^ k = 1 := congrArg Units.val (MonoidHom.mem_ker.mp u.2)
    have hwz := mul_ne_zero hw u.1.ne_zero
    exact ⟨⟨w * u.1.val, (differences_zero_iff hwz).mpr (by rw [mul_pow, hu, mul_one]; exact hwa)⟩, hwz⟩)
    ⟨by
      intro u v h
      apply Subtype.ext
      apply Units.ext
      exact mul_left_cancel₀ hw (congrArg (fun y : C => ((y.1 : P) : K)) h),
     by
      intro y
      let z := (y.1 : K) / w
      have hz : z ≠ 0 := div_ne_zero y.2 hw
      have hp : z ^ k = 1 := by
        change ((y.1 : K) / w) ^ k = 1
        rw [div_pow, (differences_zero_iff y.2).mp y.1.2, hwa, div_self ha]
      let u : H := ⟨Units.mk0 z hz, Units.ext hp⟩
      exact ⟨u, Subtype.ext (Subtype.ext (mul_div_cancel₀ _ hw))⟩⟩
  have h0 : Nat.card C₀ = 1 := by
    let e₀ : C₀ ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨0, map_zero _⟩, rfl⟩
        left_inv := fun y => Subtype.ext (Subtype.ext y.2.symm)
        right_inv := fun _ => rfl }
    simpa using Nat.card_congr e₀
  have hcard := Nat.card_congr (Equiv.sumCompl (fun y : P => (y : K) = 0))
  change Nat.card (C₀ ⊕ C) = Nat.card P at hcard
  rw [Nat.card_sum, h0, ← Nat.card_congr e, hH] at hcard
  change Nat.card P = _
  have hpos : 0 < (2 : ℕ) ^ (m.gcd r) := by positivity
  omega

omit [Fintype K] in
/-- Every nonempty fiber is a translate of the kernel. -/
theorem card_differences_fiber {r : ℕ} {a c w : K} (hw : differences r a w = c) :
    Nat.card {y : K // differences r a y = c} =
      Nat.card {y : K // differences r a y = 0} := by
  apply Nat.card_congr
  exact
    { toFun := fun y => ⟨y.1 - w, by rw [map_sub, y.2, hw, sub_self]⟩
      invFun := fun z => ⟨z.1 + w, by rw [map_add, z.2, hw, zero_add]⟩
      left_inv := fun y => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }


omit [CharP K 2] in
theorem normPower_fixed {m r : ℕ} {a : K} (ha : a ≠ 0)
    (hK : Fintype.card K = 2 ^ m) :
    (a ^ normPower m r) ^ (2 ^ r) = a ^ normPower m r := by
  let N := Nat.card Kˣ
  let k := 2 ^ r - 1
  let g := N.gcd k
  have hg := units_gcd m r hK
  have hN : N = 2 ^ m - 1 := by dsimp [N]; rw [Nat.card_units, Nat.card_eq_fintype_card, hK]
  change g = 2 ^ (m.gcd r) - 1 at hg
  have hnorm : normPower m r = N / g := by unfold normPower; rw [← hN, ← hg]
  obtain ⟨w, hw⟩ := Nat.gcd_dvd_right N k
  have hd : normPower m r * k = N * w := by
    change k = g * w at hw
    rw [hnorm, hw, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left N k)]
  have hn : a ^ N = 1 := by
    change a ^ Nat.card Kˣ = 1
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one a ha
  have hk : k + 1 = 2 ^ r :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  nth_rw 1 [← hk]
  rw [pow_succ, ← pow_mul, hd, pow_mul, hn, one_pow, one_mul]

omit [CharP K 2] in
theorem relative_norm_one_iff {m r : ℕ} {a b : K} (ha : a ≠ 0)
    (hK : Fintype.card K = 2 ^ m) :
    (b / a ^ (2 ^ r)) ^ normPower m r = 1 ↔
      b ^ normPower m r = a ^ normPower m r := by
  rw [div_pow, ← pow_mul, mul_comm (2 ^ r), pow_mul, normPower_fixed ha hK,
    div_eq_iff (pow_ne_zero _ ha), one_mul]

theorem proper_degree_power_le {m r : ℕ} (hr : 0 < r) (hrm : r < m) :
    ((2 : ℕ) ^ (m.gcd r)) ^ 2 ≤ 2 ^ m := by
  let d := m.gcd r
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hr
  have hlt : d < m := (Nat.gcd_le_right _ hr).trans_lt hrm
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left m r
  have hk2 : 2 ≤ k := by
    by_contra! h
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with he | he
    · rw [he, mul_zero] at hk
      omega
    · rw [he, mul_one] at hk
      omega
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by
    change d * 2 ≤ m
    exact (Nat.mul_le_mul_left d hk2).trans_eq hk.symm)


/-- A normalized agreement fiber between an affine map and a semilinear map. -/
theorem affine_semilinear_agreement_card {m r : ℕ} {a b c d : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (hK : Fintype.card K = 2 ^ m)
    (hn : (c / a) ^ normPower m r = 1) :
    Nat.card {y : K // a * y ^ (2 ^ r) + b = c * y + d} = 0 ∨
      Nat.card {y : K // a * y ^ (2 ^ r) + b = c * y + d} = 2 ^ (m.gcd r) := by
  have he (y : K) : a * y ^ (2 ^ r) + b = c * y + d ↔
      differences r (c / a) y = (d - b) / a := by
    change _ ↔ y ^ (2 ^ r) - c / a * y = _
    rw [div_mul_eq_mul_div, sub_div' ha, div_left_inj₀ ha]
    constructor <;> intro h <;> linear_combination h
  have hcard := Nat.card_congr (Equiv.subtypeEquivRight he)
  by_cases h : ∃ w, differences r (c / a) w = (d - b) / a
  · obtain ⟨w, hw⟩ := h
    right
    rw [hcard, card_differences_fiber hw, card_differences_kernel (div_ne_zero hc ha) hK hn]
  · left
    rw [hcard]
    have : IsEmpty {y : K // differences r (c / a) y = (d - b) / a} :=
      ⟨fun y => h ⟨y.1, y.2⟩⟩
    simp

end SemilinearSquare
