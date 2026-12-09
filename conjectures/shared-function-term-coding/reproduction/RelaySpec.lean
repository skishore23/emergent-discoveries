import Mathlib.Algebra.Field.Basic

namespace SharedRelay

/-- The original ordered four outputs, using the same function in all positions. -/
def output {A : Type*} (f : A → A → A) (u : A × A × A × A) : A × A × A × A :=
  (f u.1 u.2.2.1, f u.1 u.2.2.2, f u.2.1 u.2.2.1, f u.2.1 u.2.2.2)

def reciprocal {K : Type*} [Field K] (x y : K) : K :=
  x * y + x⁻¹

def hasGoodRowsAndColumns {K : Type*} [Field K] (u : K × K × K × K) : Prop :=
  u.1 ≠ 0 ∧ u.2.1 ≠ 0 ∧ u.2.1 ≠ u.1 ∧ u.2.1 ≠ -u.1 ∧ u.2.2.1 ≠ u.2.2.2

/-- No original input whatsoever shares the output of an input satisfying the guard. -/
def ReciprocalSingletonRecovery (K : Type*) [Field K] : Prop :=
  ∀ u v : K × K × K × K, hasGoodRowsAndColumns u →
    output reciprocal u = output reciprocal v → u = v

end SharedRelay
