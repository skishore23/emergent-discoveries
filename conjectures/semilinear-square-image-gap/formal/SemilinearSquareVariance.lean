import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset

namespace SemilinearSquare

/-- Centered incidence tables with bounded second moments give the audited
lower bound for the number of cross agreements. -/
theorem agreement_lower_of_incidence_moments {α : Type*} [Fintype α]
    {q u v : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcard : (Fintype.card α : ℝ) = q ^ 2) (A B : α → ℝ)
    (hA : ∑ x, A x = q * u) (hB : ∑ x, B x = q * v)
    (hA₂ : ∑ x, A x ^ 2 ≤ u ^ 2 + (q - 1) * u)
    (hB₂ : ∑ x, B x ^ 2 ≤ v ^ 2 + (q - 1) * v) :
    u * v - (q - 1) * Real.sqrt (u * v) ≤ ∑ x, A x * B x := by
  let a x := A x - u / q
  let b x := B x - v / q
  have hq0 : q ≠ 0 := by linarith
  have centered (X : α → ℝ) (w : ℝ) (hX : ∑ x, X x = q * w) :
      (∑ x, (X x - w / q) ^ 2) = (∑ x, X x ^ 2) - w ^ 2 := by
    have hex (x : α) : (X x - w / q) ^ 2 = X x ^ 2 - (2 * (w / q)) * X x + (w / q) ^ 2 := by ring
    simp_rw [hex, sum_add_distrib, sum_sub_distrib]
    rw [← mul_sum, hX]
    simp [hcard]
    field_simp
    ring
  have ha : ∑ x, a x ^ 2 ≤ (q - 1) * u := by
    change (∑ x, (A x - u / q) ^ 2) ≤ _
    rw [centered A u hA]
    linarith
  have hb : ∑ x, b x ^ 2 ≤ (q - 1) * v := by
    change (∑ x, (B x - v / q) ^ 2) ≤ _
    rw [centered B v hB]
    linarith
  have hab : (∑ x, a x * b x) = (∑ x, A x * B x) - u * v := by
    have hex (x : α) : a x * b x =
        A x * B x - A x * (v / q) - (u / q) * B x + (u / q) * (v / q) := by
      dsimp [a, b]
      ring
    simp_rw [hex, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
    rw [hA, hB]
    simp [hcard]
    field_simp
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset α)) a b
  have hprod : (∑ x, a x ^ 2) * (∑ x, b x ^ 2) ≤
      ((q - 1) * Real.sqrt (u * v)) ^ 2 := by
    calc
      _ ≤ ((q - 1) * u) * ((q - 1) * v) :=
        mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hq) hu)
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hu hv)]; ring
  have hbound := abs_le.mp
    ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by linarith : 0 ≤ q - 1) (Real.sqrt_nonneg _))).mp
      (by simpa [sq_abs] using hcs.trans hprod))
  rw [hab] at hbound
  linarith [hbound.1]

end SemilinearSquare
