import RelaySpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SharedRelay

variable {K : Type*} [Field K]

private theorem onLine (a b y : K) (ha : a ≠ 0) :
    reciprocal b y = (b / a) * reciprocal a y + (b⁻¹ - (b / a) * a⁻¹) := by
  unfold reciprocal
  field_simp
  ring

private theorem lineDetermined {a b m n c d : K} (hab : a ≠ b)
    (h₁ : m * a + c = n * a + d) (h₂ : m * b + c = n * b + d) :
    m = n ∧ c = d := by
  have hprod : (m - n) * (a - b) = 0 := by
    linear_combination h₁ - h₂
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hab))
  exact ⟨hm, add_left_cancel (by simpa only [hm] using h₁)⟩

private theorem intercept (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    b⁻¹ - (b / a) * a⁻¹ = ((b / a)⁻¹ - b / a) * a⁻¹ := by
  field_simp

private theorem inverseSubNonzero {m : K} (hm : m ≠ 0) (hpos : m ≠ 1) (hneg : m ≠ -1) :
    m⁻¹ - m ≠ 0 := by
  intro h
  have hsquare : m * m = 1 := calc
    m * m = m⁻¹ * m := congrArg (· * m) (sub_eq_zero.mp h).symm
    _ = 1 := inv_mul_cancel₀ hm
  have hfactor : (m - 1) * (m + 1) = 0 := by
    linear_combination hsquare
  rcases mul_eq_zero.mp hfactor with hz | hz
  · exact hpos (sub_eq_zero.mp hz)
  · apply hneg
    linear_combination hz

private theorem rowInjective {a y z : K} (ha : a ≠ 0)
    (h : reciprocal a y = reciprocal a z) : y = z :=
  mul_left_cancel₀ ha (add_right_cancel h)

theorem reciprocalSingletonRecovery : ReciprocalSingletonRecovery K := by
  rintro ⟨a, b, y, z⟩ ⟨a', b', y', z'⟩ ⟨ha, hb, hba, hneg, hyz⟩ h
  have h₁ : reciprocal a y = reciprocal a' y' := congrArg (·.1) h
  have h₂ : reciprocal a z = reciprocal a' z' := congrArg (·.2.1) h
  have h₃ : reciprocal b y = reciprocal b' y' := congrArg (·.2.2.1) h
  have h₄ : reciprocal b z = reciprocal b' z' := congrArg (·.2.2.2) h
  have hfirst : reciprocal a y ≠ reciprocal a z := fun he => hyz (rowInjective ha he)
  have hsecond : reciprocal b y ≠ reciprocal b z := fun he => hyz (rowInjective hb he)
  have ha' : a' ≠ 0 := by
    intro hz
    apply hfirst
    rw [h₁, h₂, hz]
    simp [reciprocal]
  have hb' : b' ≠ 0 := by
    intro hz
    apply hsecond
    rw [h₃, h₄, hz]
    simp [reciprocal]
  have hp₁ := (onLine a b y ha).symm.trans (h₃.trans (onLine a' b' y' ha'))
  have hp₂ := (onLine a b z ha).symm.trans (h₄.trans (onLine a' b' z' ha'))
  rw [← h₁] at hp₁
  rw [← h₂] at hp₂
  obtain ⟨hquot, hint⟩ := lineDetermined hfirst hp₁ hp₂
  rw [intercept a b ha hb, intercept a' b' ha' hb', ← hquot] at hint
  have hcoefficient : (b / a)⁻¹ - b / a ≠ 0 := by
    apply inverseSubNonzero (div_ne_zero hb ha)
    · intro hunit
      apply hba
      simpa using (div_eq_iff ha).mp hunit
    · intro hunit
      apply hneg
      simpa using (div_eq_iff ha).mp hunit
  have heqa : a = a' := inv_injective (mul_left_cancel₀ hcoefficient hint)
  subst a'
  have heqb : b = b' := by
    have hquot' := congrArg (· * a) hquot
    simpa only [div_mul_cancel₀ _ ha] using hquot'
  subst b'
  rw [rowInjective ha h₁, rowInjective ha h₂]

#print SharedRelay.ReciprocalSingletonRecovery
#print axioms SharedRelay.reciprocalSingletonRecovery

end SharedRelay
