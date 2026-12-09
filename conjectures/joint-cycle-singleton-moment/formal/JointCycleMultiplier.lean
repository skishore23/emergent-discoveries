import JointCycleBranches
import JointCycleLinearWeights

open Finset

namespace JointCycle

variable {K : Type*} [Field K] {t : ℕ}

def branchExponent {l : ℕ} (G : Fin l → Prop) [DecidablePred G] (i : Fin l) : ℕ :=
  if G i then t else 1

theorem rightSlope_eq_ratio {l : ℕ} (G : Fin l → Prop) [DecidablePred G]
    (z : Fin l → Alphabet K × Alphabet K) (i : Fin l) :
    rightSlope (t := t) G z i =
      (z (next i)).1.val ^ branchExponent (t := t) G (next i) /
      (z i).2.val ^ branchExponent (t := t) G (next i) := by
  by_cases h : G (next i) <;> simp [branchExponent, rightSlope, h, div_pow]

/-- The actual branch multiplier factors by right vertex, so changing a single
right label changes exactly one local ratio. -/
theorem branch_return_slope {l : ℕ} (G : Fin (l + 1) → Prop) [DecidablePred G]
    (z : Fin (l + 1) → Alphabet K × Alphabet K) :
    (prefixCoeffs (periodic (rightSlope (t := t) G z))
      (periodic (rightShift (t := t) G z)) (l + 1)).1 =
      ∏ i, (z i).1.val ^ branchExponent (t := t) G i /
        (z i).2.val ^ branchExponent (t := t) G (next i) := by
  rw [prefix_slope, ← Fin.prod_univ_eq_prod_range]
  simp_rw [periodic_val, rightSlope_eq_ratio, prod_div_distrib]
  congr 1
  simpa only [nextEquiv_apply] using
    (nextEquiv l).prod_comp (fun i => (z i).1.val ^ branchExponent (t := t) G i)

end JointCycle
