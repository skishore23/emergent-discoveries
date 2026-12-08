import Mathlib

/-! Revised statement for independent elaboration, scope review, and pinning. -/

open scoped BigOperators

namespace Emergent.FoldedCube.Rev2

abbrev Vertex (k : ℕ) := Fin (2 * k) → ZMod 2

def step (k : ℕ) (i : Fin (2 * k)) : Vertex k :=
  fun j => if j = i then 1 else 0

def antipode (k : ℕ) : Vertex k := fun _ => 1

/-- The coordinate functional on the space of vertex words. -/
def readAt (k : ℕ) (K : Type*) [Field K] (v : Vertex k) :
    (Vertex k → K) →ₗ[K] K :=
  LinearMap.proj v

/-- The native fitting operator, normalized to have diagonal one. -/
def fitting (k : ℕ) (K : Type*) [Field K]
    (a : Fin (2 * k) → K) (b : K) :
    (Vertex k → K) →ₗ[K] (Vertex k → K) :=
  LinearMap.pi fun v =>
    readAt k K v + (∑ i, a i • readAt k K (v + step k i)) +
      b • readAt k K (v + antipode k)

def storageSpace (k : ℕ) (K : Type*) [Field K]
    (a : Fin (2 * k) → K) (b : K) : Submodule K (Vertex k → K) :=
  (fitting k K a b).ker

def ScalarDimension : Prop := by
  classical
  exact ∀ (k : ℕ), 2 ≤ k →
    ∀ (K : Type) [Field K] [CharP K 2]
      (a : Fin (2 * k) → K) (b : K),
      Module.finrank K (storageSpace k K a b) =
        if 1 + (∑ i, a i) + b ≠ 0 then 0
        else if ∃ i, a i ≠ b then 2 ^ (2 * k - 1)
        else 2 ^ (2 * k - 1) + 2 ^ (k - 1)

end Emergent.FoldedCube.Rev2
