import AdaptiveChordThinning
import PhysicalStartAverage
import RelabeledInversePentagonAggregation
import Mathlib.Tactic.NormNum

namespace RelabeledInverse

open ArbitraryAffine (Word)
open scoped BigOperators

theorem pentagon_common_chord_loss : pentagonCommonChordLoss := by
  apply pentagon_common_chord_loss_of_moments
  intro n m k g s₀ hs
  obtain ⟨rows, l, r, hd, hl, hr⟩ := hs
  obtain ⟨p, hp, hminor⟩ := paired_pivot_sets g s₀ rows l r hd hl hr
  let R (s : Word 5 m) := ((p (s ∘ l)).filter fun i => s (r i) = s₀ (r i)).card
  let f (u v : Word 5 k) : ℚ := (7/8) ^ ((p u).filter fun i => v i = s₀ (r i)).card
  refine ⟨R, hminor, ?_⟩
  obtain ⟨c, hc, hs⟩ := full_start_sum l r hd f
  have hpair : (∑ u : Word 5 k, ∑ v : Word 5 k, f u v) =
      5^(2*k) * (199/200 : ℚ)^k := by
    have h := twoStageMatchingSum (s₀ ∘ l) (s₀ ∘ r) p hp (7/8)
    norm_num at h
    exact h
  change (∑ s : Word 5 m, f (s ∘ l) (s ∘ r)) = _
  rw [hs, hpair, ← mul_assoc, hc]

/-- Exact density loss for pentagon charts with any unary-sum decoder. -/
theorem pentagon_unary_sum : pentagonUnarySumStatement :=
  pentagon_unary_sum_of_commonChordLoss pentagon_common_chord_loss

theorem pentagon_unary_sum_explicit {n m : ℕ}
    (hwidth : 384160000000 * m ≤ (384160000000 + 1) * n)
    (D : Finset (Word 5 n)) (b : ArbitraryAffine.Domain D → Word 5 m)
    (offset : ArbitraryAffine.Domain D → Fin m → ℝ)
    (hInv : HasUnarySumInverse b) (hPres : QuadraticInverse.Preserves 2 b offset) :
    D.card^384160000000 * 2^n ≤ 5^(384160000000*n) := by
  have hL : 4*2401*SparseInverse.L 1 = 384160000000 := by decide
  have h := pentagon_unary_sum_bound pentagon_common_chord_loss
    (by simpa only [hL] using hwidth) D b offset hInv hPres
  simpa only [hL] using h

end RelabeledInverse

#print axioms RelabeledInverse.pentagon_common_chord_loss
#print axioms RelabeledInverse.pentagon_unary_sum
#print axioms RelabeledInverse.pentagon_unary_sum_explicit
