import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace TopologyChallenge.BernerJuhasz

def EventuallyLe (f g : ℕ → ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, f n ≤ g n

structure BoundingScale (ι : Type) [LinearOrder ι] where
  wellFounded : WellFounded ((· < ·) : ι → ι → Prop)
  g : ι → ℕ → ℕ
  inc : ∀ i, StrictMono (g i)
  above : ∀ i n, n < g i n
  grows : ∀ {i j}, i ≤ j → EventuallyLe (g i) (g j)
  unbounded : ∀ h : ℕ → ℕ, ∃ i, ¬ EventuallyLe (g i) h
  countablyBounded : ∀ f : ℕ → ι, ∃ j, ∀ n, f n ≤ j
  initialBound : ∀ (j : ι) (f : {i : ι // i < j} → ℕ → ℕ), ∃ h, ∀ i, EventuallyLe (f i) h

def boundingScaleStatement : Prop :=
  ∃ (ι : Type) (order : LinearOrder ι), Nonempty (@BoundingScale ι order)

end TopologyChallenge.BernerJuhasz
