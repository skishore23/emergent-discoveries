import QuadraticInverseSpec
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace QuadraticInverse.Bias
namespace FiniteMass

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def convolution (f g : G → ℚ) (x : G) : ℚ :=
  ∑ y : G, f y * g (x - y)

theorem convolution_nonneg (f g : G → ℚ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (x : G) : 0 ≤ convolution f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg _)

theorem convolution_sum (f g : G → ℚ) :
    ∑ x : G, convolution f g x = (∑ x : G, f x) * ∑ x : G, g x := by
  unfold convolution
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight y) g

theorem convolution_assoc (f g h : G → ℚ) (x : G) :
    convolution (convolution f g) h x = convolution f (convolution g h) x := by
  simp only [convolution, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Equiv.sum_comp (Equiv.addLeft z) (fun y => f z * g (y-z) * h (x-y))]
  apply Finset.sum_congr rfl
  intro y _
  change f z * g (z+y-z) * h (x-(z+y)) = f z * (g y * h (x-z-y))
  rw [add_sub_cancel_left, sub_add_eq_sub_sub, mul_assoc]

theorem convolution_domination (f g F H : G → ℚ) (a b : ℚ)
    (hf : ∀ x, 0 ≤ f x) (hH : ∀ x, 0 ≤ H x) (hb : 0 ≤ b)
    (hle : ∀ x, f x ≤ a * F x) (hge : ∀ x, g x ≤ b * H x)
    (x : G) : convolution f g x ≤ (a * b) * convolution F H x := by
  unfold convolution
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  calc
    f y * g (x-y) ≤ f y * (b * H (x-y)) :=
      mul_le_mul_of_nonneg_left (hge _) (hf _)
    _ ≤ (a * F y) * (b * H (x-y)) :=
      mul_le_mul_of_nonneg_right (hle _) (mul_nonneg hb (hH _))
    _ = (a*b) * (F y * H (x-y)) := by ring

open Classical in
noncomputable def iterate (f : G → ℚ) : ℕ → G → ℚ
  | 0 => fun x => if x = 0 then 1 else 0
  | t + 1 => convolution f (iterate f t)

theorem iterate_nonneg (f : G → ℚ) (hf : ∀ x, 0 ≤ f x) (t : ℕ) (x : G) :
    0 ≤ iterate f t x := by
  induction t generalizing x with
  | zero =>
    classical
    by_cases h : x = 0 <;> simp [iterate, h]
  | succ t ih => exact convolution_nonneg f _ hf ih x

theorem iterate_sum (f : G → ℚ) (hf : ∑ x : G, f x = 1) (t : ℕ) :
    ∑ x : G, iterate f t x = 1 := by
  induction t with
  | zero =>
    classical
    simp [iterate]
  | succ t ih => rw [iterate, convolution_sum, hf, ih, mul_one]

theorem iterate_add (f : G → ℚ) (s t : ℕ) (x : G) :
    iterate f (s+t) x = convolution (iterate f s) (iterate f t) x := by
  classical
  induction s generalizing x with
  | zero => simp [iterate, convolution]
  | succ s ih =>
    rw [Nat.succ_add, iterate, iterate, convolution_assoc]
    rw [show iterate f (s+t) = convolution (iterate f s) (iterate f t) from funext ih]

theorem iterate_block (f : G → ℚ) (s t : ℕ) (x : G) :
    iterate (iterate f s) t x = iterate f (t*s) x := by
  induction t generalizing x with
  | zero => simp [iterate]
  | succ t ih =>
    rw [iterate, Nat.succ_mul, Nat.add_comm, iterate_add]
    rw [show iterate (iterate f s) t = iterate f (t*s) from funext ih]

theorem iterate_domination (f F : G → ℚ) (a : ℚ)
    (hf : ∀ x, 0 ≤ f x) (hF : ∀ x, 0 ≤ F x) (ha : 0 ≤ a)
    (hle : ∀ x, f x ≤ a * F x) (t : ℕ) (x : G) :
    iterate f t x ≤ a^t * iterate F t x := by
  induction t generalizing x with
  | zero => simp [iterate]
  | succ t ih =>
    rw [iterate, iterate, pow_succ']
    exact convolution_domination f _ F _ a _ hf (iterate_nonneg F hF t)
      (pow_nonneg ha _) hle ih x

theorem iterate_vanishes (rank : G → ℕ) (hzero : rank 0 = 0)
    (hadd : ∀ x y, rank (x+y) ≤ rank x + rank y)
    (f : G → ℚ) (r : ℕ) (hf : ∀ x, r < rank x → f x = 0)
    (t : ℕ) (x : G) (hx : t*r < rank x) : iterate f t x = 0 := by
  induction t generalizing x with
  | zero =>
    classical
    have hne : x ≠ 0 := by intro he; simp [he, hzero] at hx
    simp [iterate, hne]
  | succ t ih =>
    rw [iterate, convolution]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : r < rank y
    · simp [hf y h]
    · have hxy := hadd y (x-y)
      rw [add_sub_cancel] at hxy
      rw [Nat.succ_mul] at hx
      have h' : t*r < rank (x-y) := by omega
      simp [ih (x-y) h']

set_option maxHeartbeats 1000000 in
theorem mixing_upper (f h : G → ℚ) (theta : ℚ)
    (ht' : theta ≤ 1) (hh : ∀ x, 0 ≤ h x) (hs : ∑ x : G, h x = 1)
    (hf : ∑ x : G, f x = 1)
    (hmix : ∀ x, f x = theta / Fintype.card G + (1-theta) * h x)
    (t : ℕ) (x : G) :
    iterate f t x ≤ 1 / Fintype.card G +
      (1 - 1 / Fintype.card G) * (1-theta)^t := by
  classical
  induction t generalizing x with
  | zero =>
    have he : (1:ℚ) / Fintype.card G +
        (1 - 1 / Fintype.card G) * (1-theta)^0 = 1 := by ring
    rw [he]
    by_cases hx : x = 0 <;> simp [iterate, hx]
  | succ t ih =>
    rw [iterate, convolution]
    simp_rw [hmix, add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum : (∑ y : G, iterate f t (x-y)) = 1 := by
      exact (Equiv.sum_comp (Equiv.subLeft x) (iterate f t)).trans (iterate_sum f hf t)
    rw [hsum, mul_one]
    let C : ℚ := 1 / Fintype.card G + (1 - 1 / Fintype.card G) * (1-theta)^t
    have hbound : (∑ y : G, h y * iterate f t (x-y)) ≤ C := by
      calc
        _ ≤ ∑ y : G, h y * C :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hh _)
        _ = C := by rw [← Finset.sum_mul, hs, one_mul]
    have hstep := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr ht')
    calc
      _ ≤ theta / Fintype.card G + (1-theta) * C := add_le_add_right hstep _
      _ = _ := by dsimp [C]; rw [pow_succ]; ring

theorem mixing_minorization (f : G → ℚ) (theta : ℚ) (ht : theta < 1)
    (hf : ∑ x : G, f x = 1)
    (hl : ∀ x, theta / Fintype.card G ≤ f x) (t : ℕ) (x : G) :
    iterate f t x ≤ 1 / Fintype.card G +
      (1 - 1 / Fintype.card G) * (1-theta)^t := by
  classical
  let h (x : G) := (f x - theta / Fintype.card G) / (1-theta)
  have hpos : 0 < 1-theta := sub_pos.mpr ht
  have hc : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hconst : (∑ _x : G, theta / Fintype.card G) = theta := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc]
  have hn (x : G) : 0 ≤ h x := div_nonneg (sub_nonneg.mpr (hl x)) hpos.le
  have hs : ∑ x : G, h x = 1 := by
    change (∑ x : G, (f x - theta / Fintype.card G) * (1-theta)⁻¹) = 1
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hf, hconst, mul_inv_cancel₀ hpos.ne']
  apply mixing_upper f h theta ht.le hn hs hf _ t x
  intro y
  dsimp [h]
  rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]

/-- A normalized conditioned law transfers a pointwise mixing bound to a rank count. -/
theorem low_rank_count (rank : G → ℕ) (hzero : rank 0 = 0)
    (hadd : ∀ x y, rank (x+y) ≤ rank x + rank y)
    (f F : G → ℚ) (a C : ℚ) (ha : 0 ≤ a)
    (hf : ∀ x, 0 ≤ f x) (hF : ∀ x, 0 ≤ F x)
    (hfs : ∑ x : G, f x = 1) (hle : ∀ x, f x ≤ a * F x)
    (r t : ℕ) (hs : ∀ x, r < rank x → f x = 0)
    (hmix : ∀ x, iterate F t x ≤ C) :
    1 ≤ ((Finset.univ.filter fun x => rank x ≤ t*r).card : ℚ) * (a^t*C) := by
  classical
  let L : Finset G := Finset.univ.filter fun x => rank x ≤ t*r
  have hz : ∀ x ∈ (Finset.univ : Finset G), x ∉ L → iterate f t x = 0 := by
    intro x _ hx
    apply iterate_vanishes rank hzero hadd f r hs t x
    simpa [L, not_le] using hx
  calc
    1 = ∑ x : G, iterate f t x := (iterate_sum f hfs t).symm
    _ = ∑ x ∈ L, iterate f t x := (Finset.sum_subset (Finset.subset_univ L) hz).symm
    _ ≤ ∑ _x ∈ L, a^t*C :=
      Finset.sum_le_sum fun x _ => (iterate_domination f F a hf hF ha hle t x).trans
        (mul_le_mul_of_nonneg_left (hmix x) (pow_nonneg ha _))
    _ = _ := by simp [L, nsmul_eq_mul]

omit [AddCommGroup G] in
/-- Split the rank moment at a threshold with the high-rank contribution small. -/
theorem rank_tail (rank : G → ℕ) (F : G → ℚ) (rho a : ℚ) (r : ℕ)
    (hF : ∀ x, 0 ≤ F x) (hfs : ∑ x : G, F x = 1)
    (hρ : 0 ≤ rho) (hρ' : rho ≤ 1)
    (hmoment : 2*a ≤ ∑ x : G, F x * rho^(rank x))
    (hcut : rho^r ≤ a) :
    a ≤ ∑ x ∈ Finset.univ.filter (fun x => rank x ≤ r), F x := by
  classical
  let L : Finset G := Finset.univ.filter fun x => rank x ≤ r
  have ha : 0 ≤ a := (pow_nonneg hρ _).trans hcut
  have hpoint (x : G) : F x * rho^(rank x) ≤ (if x ∈ L then F x else 0) + a * F x := by
    by_cases hx : rank x ≤ r
    · have hx' : x ∈ L := by simpa [L] using hx
      rw [ite_eq_left hx']
      have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := rank x) hρ hρ') (hF x)
      rw [mul_one] at h
      exact h.trans (le_add_of_nonneg_right (mul_nonneg ha (hF x)))
    · have hx' : x ∉ L := by simpa [L] using hx
      rw [ite_eq_right hx', zero_add, mul_comm a]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hρ hρ' (Nat.le_of_lt (Nat.lt_of_not_ge hx))).trans hcut) (hF x)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hfs, mul_one, ← Finset.sum_filter] at hsum
  have he : Finset.univ.filter (· ∈ L) = L := by ext x; simp
  rw [he] at hsum
  change a ≤ ∑ x ∈ L, F x
  apply le_of_add_le_add_right (a := a)
  simpa [two_mul] using hmoment.trans hsum

open Classical in
noncomputable def condition (F : G → ℚ) (L : Finset G) (x : G) : ℚ :=
  if x ∈ L then F x / (∑ y ∈ L, F y) else 0

omit [AddCommGroup G] in
theorem condition_facts (F : G → ℚ) (L : Finset G) (a : ℚ)
    (hF : ∀ x, 0 ≤ F x) (ha : 0 < a) (hmass : 1/a ≤ ∑ x ∈ L, F x) :
    (∀ x, 0 ≤ condition F L x) ∧ (∑ x : G, condition F L x) = 1 ∧
      (∀ x, condition F L x ≤ a * F x) ∧ (∀ x ∉ L, condition F L x = 0) := by
  classical
  have hp : 0 < ∑ x ∈ L, F x := (div_pos zero_lt_one ha).trans_le hmass
  refine ⟨?_, ?_, ?_, fun x hx => by simp [condition, hx]⟩
  · intro x
    unfold condition
    split
    · exact div_nonneg (hF x) hp.le
    · exact le_rfl
  · simp only [condition, ← Finset.sum_filter]
    have he : Finset.univ.filter (· ∈ L) = L := by ext x; simp
    rw [he]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ hp.ne']
  · intro x
    unfold condition
    split
    · apply (div_le_iff₀ hp).mpr
      have hh := (div_le_iff₀ ha).mp hmass
      calc
        F x = F x * 1 := by ring
        _ ≤ F x * ((∑ y ∈ L, F y) * a) := mul_le_mul_of_nonneg_left hh (hF x)
        _ = a * F x * ∑ y ∈ L, F y := by ring
    · exact mul_nonneg ha.le (hF x)

end FiniteMass
end QuadraticInverse.Bias
