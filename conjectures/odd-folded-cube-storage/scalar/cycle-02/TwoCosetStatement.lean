import FoldedCubeStatementRev2

/-! New statement draft for independent scope review and pinning. -/

open scoped BigOperators

namespace Emergent.FoldedCube.Rev2

def guardedFitting (k : ℕ) (K : Type*) [Field K]
    (ell : Vertex k →ₗ[ZMod 2] ZMod 2)
    (a : ZMod 2 → Fin (2 * k) → K) (b : ZMod 2 → K) :
    (Vertex k → K) →ₗ[K] (Vertex k → K) :=
  LinearMap.pi fun v =>
    readAt k K v + (∑ i, a (ell v) i • readAt k K (v + step k i)) +
      b (ell v) • readAt k K (v + antipode k)

def guardedWeight {K : Type*} [Field K] (c : K) (i j : ZMod 2) : K :=
  if j = 0 then 1 else if i = 0 then c else c⁻¹

def TwoCosetClassification : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (K : Type) [Field K] [CharP K 2]
      (ell : Vertex k →ₗ[ZMod 2] ZMod 2), ell ≠ 0 →
    ∀ (a : ZMod 2 → Fin (2 * k) → K) (b : ZMod 2 → K),
      let d := Module.finrank K (guardedFitting k K ell a b).ker
      let aboveHalf := ∃ c : K, c ≠ 0 ∧
        (∀ i j, a i j = guardedWeight c i (ell (step k j))) ∧
        (∀ i, b i = guardedWeight c i (ell (antipode k)))
      (2 ^ (2 * k - 1) < d ↔ aboveHalf) ∧
      (aboveHalf → d = 2 ^ (2 * k - 1) + 2 ^ (k - 1))

end Emergent.FoldedCube.Rev2
