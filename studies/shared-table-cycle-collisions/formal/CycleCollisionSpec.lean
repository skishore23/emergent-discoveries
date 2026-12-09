import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace CycleCollision

abbrev Assignment (n l : ℕ) := (Fin l → Fin n) × (Fin l → Fin n)

def next (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- For right vertex i, report the outputs on edges from left i and left i+1. -/
def output (f : Fin n → Fin n → Fin n) (input : Assignment n l) :
    Fin l → Fin n × Fin n :=
  fun i => (f (input.1 i) (input.2 i), f (input.1 (next i)) (input.2 i))

/-- The second fiber moment is the number of ordered assignments with equal outputs. -/
def collisionCount (f : Fin n → Fin n → Fin n) (l : ℕ) : ℕ :=
  ((Finset.univ : Finset (Assignment n l × Assignment n l)).filter
    (fun inputs => output f inputs.1 = output f inputs.2)).card

def statement : Prop :=
  ∀ (n l s : ℕ) (f : Fin n → Fin n → Fin n), 2 ≤ n → 2 ≤ l → n - 1 ≤ s ^ 2 →
    n ^ (2 * l) * (n - 1 - 2 * s) ^ (2 * l) ≤
      (n - 1) ^ (2 * l) * (collisionCount f l - n ^ (2 * l))

end CycleCollision
