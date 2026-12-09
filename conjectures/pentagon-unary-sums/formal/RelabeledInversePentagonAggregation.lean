import RelabeledInversePentagonWindow
import RelabeledInversePentagonProof

open scoped BigOperators

namespace RelabeledInverse

open ArbitraryAffine (Word restricted)

/-- Average the fixed-window estimate using a supplied minor size at each
physical start and its exact rational moment. -/
theorem pentagon_common_chord_loss_of_moment {n m k : ℕ}
    (B : Finset (Word 5 m)) (a : Word 5 n) (g : UnaryTerms 5 n m)
    (R : Word 5 m → ℕ) (hminor : ∀ s, HasCommonChordMinors g s (R s))
    (hmoment : (∑ s : Word 5 m, (7/8 : ℚ)^(R s)) = 5^m * (199/200)^k)
    (hcap : ∀ (s : Word 5 m) (i : Fin n),
      ((restricted B (fun y => y) 2 s).image (fun y => unaryDecoder a g y i)).card ≤ 2) :
    B.card * 200^k ≤ 5^m * 199^k := by
  let W (s : Word 5 m) := (restricted B (fun y => y) 2 s).card
  have hpoint (s : Word 5 m) : (W s : ℚ) ≤ 2^m * (7/8 : ℚ)^(R s) := by
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast pentagon_fixed_window_energy B a g s (hminor s) (hcap s)
  have hnat : (∑ s : Word 5 m, W s) = B.card * 2^m := by
    simpa only [W, Fintype.card_fin] using
      ArbitraryAffine.sum_restricted_card (p := 5) (q := 2) (by decide) B (fun y => y)
  have htotal : (B.card : ℚ) * 2^m ≤ 2^m * (5^m * (199/200 : ℚ)^k) := by
    calc
      (B.card : ℚ) * 2^m = ∑ s : Word 5 m, (W s : ℚ) := by exact_mod_cast hnat.symm
      _ ≤ ∑ s : Word 5 m, 2^m * (7/8 : ℚ)^(R s) := Finset.sum_le_sum (fun s _ => hpoint s)
      _ = _ := by rw [← Finset.mul_sum, hmoment]
  have hcancel : (B.card : ℚ) ≤ 5^m * (199/200 : ℚ)^k := by
    apply le_of_mul_le_mul_left ?_ (show (0 : ℚ) < 2^m by positivity)
    simpa only [mul_comm (2^m : ℚ) (B.card : ℚ)] using htotal
  rw [div_pow, ← mul_div_assoc] at hcancel
  have hclear := (le_div_iff₀ (show (0 : ℚ) < 200^k by positivity)).mp hcancel
  exact_mod_cast hclear

/-- A moment construction for each initial minor pair suffices for the pinned
common-chord loss, independently of the occupied bin set. -/
theorem pentagon_common_chord_loss_of_moments
    (hmoments : ∀ (n m k : ℕ) (g : UnaryTerms 5 n m) (s₀ : Word 5 m),
      HasCommonChordMinors g s₀ k →
      ∃ R : Word 5 m → ℕ, (∀ s, HasCommonChordMinors g s (R s)) ∧
        (∑ s : Word 5 m, (7/8 : ℚ)^(R s)) = 5^m * (199/200)^k) :
    pentagonCommonChordLoss := by
  intro n m k B a g s₀ hminor hcap
  obtain ⟨R, hR, hm⟩ := hmoments n m k g s₀ hminor
  exact pentagon_common_chord_loss_of_moment B a g R hR hm hcap

end RelabeledInverse

#check RelabeledInverse.pentagon_unary_sum_of_commonChordLoss
#print axioms RelabeledInverse.pentagon_common_chord_loss_of_moment
#print axioms RelabeledInverse.pentagon_common_chord_loss_of_moments
#print axioms RelabeledInverse.pentagon_unary_sum_of_commonChordLoss
