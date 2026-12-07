module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ReplaySpec

namespace GeometricCost

open scoped BigOperators

/-- Concavity of the nonnegative geometric mean, in the form used for clipped mass. -/
theorem interpolate (a b c d t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * √(a*b) + (1-t) * √(c*d) ≤
      √((t*a+(1-t)*c) * (t*b+(1-t)*d)) := by
  have hsub : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have cross_eq : √(a*b) * √(c*d) = √(a*d) * √(b*c) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha hd)]
    congr 1
    ring
  have cross : 2 * (√(a*b) * √(c*d)) ≤ a*d+b*c := by
    rw [cross_eq]
    have h := sq_nonneg (√(a*d)-√(b*c))
    nlinarith only [h, Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hb hc)]
  have lnon : 0 ≤ t * √(a*b) + (1-t) * √(c*d) :=
    add_nonneg (mul_nonneg ht (Real.sqrt_nonneg _)) (mul_nonneg hsub (Real.sqrt_nonneg _))
  have rnon : 0 ≤ (t*a+(1-t)*c) * (t*b+(1-t)*d) :=
    mul_nonneg (add_nonneg (mul_nonneg ht ha) (mul_nonneg hsub hc))
      (add_nonneg (mul_nonneg ht hb) (mul_nonneg hsub hd))
  apply (Real.le_sqrt lnon rnon).mpr
  calc
    _ = t^2*(a*b) + (1-t)^2*(c*d) +
        (t*(1-t)) * (2 * (√(a*b) * √(c*d))) := by
      have eq : (t*√(a*b)+(1-t)*√(c*d))^2 =
          t^2*(√(a*b))^2 + (1-t)^2*(√(c*d))^2
            + (t*(1-t))*(2*(√(a*b)*√(c*d))) := by ring
      rw [eq, Real.sq_sqrt (mul_nonneg ha hb), Real.sq_sqrt (mul_nonneg hc hd)]
    _ ≤ t^2*(a*b) + (1-t)^2*(c*d) + (t*(1-t))*(a*d+b*c) :=
      add_le_add_right (mul_le_mul_of_nonneg_left cross (mul_nonneg ht hsub)) _
    _ = _ := by ring

noncomputable def cost {S I : Type*} [Fintype S] [Fintype I] (u : S → I → ℝ) : ℝ :=
  ∑ s, (∑ i, √(u s i))^2

theorem pairwise_expansion {S I : Type*} [Fintype S] [Fintype I] (u : S → I → ℝ)
    (hu : ∀ s i, 0 ≤ u s i) :
    cost u = ∑ s, ∑ i, ∑ j, √(u s i * u s j) := by
  unfold cost
  apply Finset.sum_congr rfl
  intro s _
  simp only [pow_two, Finset.sum_mul_sum, Real.sqrt_mul (hu s _)]

theorem cost_concave {S I : Type*} [Fintype S] [Fintype I]
    (u v : S → I → ℝ) (hu : ∀ s i, 0 ≤ u s i) (hv : ∀ s i, 0 ≤ v s i)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * cost u + (1-t) * cost v ≤ cost (fun s i => t*u s i+(1-t)*v s i) := by
  have nonn (s : S) (i : I) : 0 ≤ t*u s i+(1-t)*v s i :=
    add_nonneg (mul_nonneg ht (hu s i)) (mul_nonneg (sub_nonneg.mpr ht') (hv s i))
  rw [pairwise_expansion u hu, pairwise_expansion v hv, pairwise_expansion _ nonn]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ =>
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => interpolate _ _ _ _ _ (hu s i) (hu s j) (hv s i) (hv s j) ht ht'


end GeometricCost

end ReplaySpec
