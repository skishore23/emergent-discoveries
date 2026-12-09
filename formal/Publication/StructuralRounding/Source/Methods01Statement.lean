import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

open scoped BigOperators

namespace Emergent.StructuralMethods

inductive Item (b : ℕ)
  | left : Fin b → Item b
  | right : Fin b → Item b
  | connector : Fin b → Fin b → Item b
  deriving DecidableEq, Fintype

def axis {b : ℕ} : Item b → Fin 7
  | .left _ => 0
  | .right _ => 5
  | .connector _ _ => 2

def linked {b : ℕ} : Item b → Item b → Prop
  | .left i, .connector i' _ => i = i'
  | .connector i' _, .left i => i = i'
  | .right j, .connector _ j' => j = j'
  | .connector _ j', .right j => j = j'
  | _, _ => False

def near (a b : Fin 7) : Prop :=
  (a.val + 7 - b.val) % 7 < 2 ∨ (b.val + 7 - a.val) % 7 < 2

def placed {b d : ℕ} (x : Item b → Fin d → Fin 7) (a : Item b)
    (s : Fin 3) : Fin (d+1) → Fin 7 :=
  Fin.cons ⟨((axis a).val+s.val)%7, Nat.mod_lt _ (by decide)⟩ (x a)

def feasible {b d : ℕ} (x : Item b → Fin d → Fin 7) (i j : Fin b)
    (f : Item b → Option (Fin 3)) : Prop :=
  (∀ s, f (.left i) = some s → s = 2) ∧
  (∀ s, f (.right j) = some s → s = 0) ∧
  ∀ a a' : Item b, a ≠ a' → ∀ s s' : Fin 3,
    f a = some s → f a' = some s' →
      ∃ h, ¬ near (placed x a s h) (placed x a' s' h)

def cost {b : ℕ} (M : ℕ) (w : Fin b → Fin b → ℕ) : Item b → ℕ
  | .left _ => M+1
  | .right _ => M+1
  | .connector i j => w i j

def discardCost {b : ℕ} (M : ℕ) (w : Fin b → Fin b → ℕ)
    (f : Item b → Option (Fin 3)) : ℕ :=
  ∑ a, if f a = none then cost M w a else 0

/-- Proposed statement. A fixed native placement instance can expose an arbitrary
matrix of exact costs under two terminal interval requests. -/
def NativeTerminalCostMatrix : Prop :=
  ∀ b : ℕ, 0 < b →
    ∃ (d : ℕ) (x : Item b → Fin d → Fin 7),
      (∀ a a' : Item b, a ≠ a' → ((∀ h, near (x a h) (x a' h)) ↔ linked a a')) ∧
      (∀ a a' : Item b, a ≠ a' → ∃ h, ¬ near (placed x a 0 h) (placed x a' 0 h)) ∧
      ∀ (M : ℕ) (w : Fin b → Fin b → ℕ),
        (∀ i j, 1 ≤ w i j ∧ w i j ≤ M) →
        ∀ i j : Fin b,
          (∃ f, feasible x i j f ∧ discardCost M w f = w i j) ∧
          (∀ f, feasible x i j f → w i j ≤ discardCost M w f)

end Emergent.StructuralMethods
