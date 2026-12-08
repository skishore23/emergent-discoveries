import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi

/-! The native cut, bonding and product-coverage statements.

The graph parameter is a distinguishability graph. Ordinary graph homomorphisms
in this module are cohomomorphisms of the corresponding complements.
The metric theorem needs additional spectrum arguments beyond these statements.
-/

namespace SpectralAccumulation

abbrev ConeVertex (V : Type) (r : ℕ) := Option (V × Fin r)

def Band {V : Type} {r : ℕ} : ConeVertex V r → ℕ
  | none => r
  | some (_, i) => i.val

def ConeAdj {V : Type} (X : SimpleGraph V) (r : ℕ) :
    ConeVertex V r → ConeVertex V r → Prop
  | none, none => False
  | none, some (_, i) => i.val + 1 = r
  | some (_, i), none => i.val + 1 = r
  | some (x, i), some (y, j) =>
      X.Adj x y ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)

def cone {V : Type} (X : SimpleGraph V) (r : ℕ) : SimpleGraph (ConeVertex V r) where
  Adj := ConeAdj X r
  symm := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨X.symm h.1, by
        rcases h.2 with h₀ | h₁ | h₂
        · exact Or.inl h₀.symm
        · exact Or.inr (Or.inr h₁)
        · exact Or.inr (Or.inl h₂)⟩
  loopless := ⟨by
    intro u h
    cases u
    · exact h
    · exact X.irrefl h.1⟩

def cutMap {V : Type} {r : ℕ} (a b : V) (k : ℕ) : ConeVertex V r → V
  | none => if r % 2 = 0 then a else b
  | some (v, i) =>
      if i.val < k then v else if i.val % 2 = 0 then a else b

def bondMap {V : Type} {r : ℕ} (hr : 0 < r) : ConeVertex V (r + 1) → ConeVertex V r
  | none => none
  | some (v, i) => some (v, ⟨i.val - 1, by omega⟩)

def cutStatement : Prop :=
  ∀ (V : Type) (X : SimpleGraph V) (a b : V) (r k : ℕ),
    X.Adj a b → k ≤ r →
    ∀ u v : ConeVertex V r,
      Band u ≠ k → Band v ≠ k → (cone X r).Adj u v →
      X.Adj (cutMap a b k u) (cutMap a b k v)

def bondingStatement : Prop :=
  ∀ (V : Type) (X : SimpleGraph V) (r : ℕ) (hr : 0 < r),
    ∀ u v : ConeVertex V (r + 1),
      (cone X (r + 1)).Adj u v → (cone X r).Adj (bondMap hr u) (bondMap hr v)

def baseStatement : Prop :=
  ∀ (V : Type) (X : SimpleGraph V) (r : ℕ) (hr : 0 < r) (u v : V),
    X.Adj u v ↔ (cone X r).Adj (some (u, ⟨0, hr⟩)) (some (v, ⟨0, hr⟩))

def coverageStatement : Prop :=
  ∀ (V : Type) (r n : ℕ) (w : Fin n → ConeVertex V r),
    Fintype.card { k : Fin n → Fin (r + 1) // ∀ i, (k i).val ≠ Band (w i) } = r ^ n

end SpectralAccumulation
