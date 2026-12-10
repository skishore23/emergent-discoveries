import BoundingScaleSpec

namespace TopologyChallenge.BernerJuhasz

open Set

def scaleRestrictionStatement : Prop :=
  ∀ {ι : Type} [LinearOrder ι] (s : BoundingScale ι) (p : ℕ ↪ ℕ)
    (D : Set ℕ) (h : ℕ → ℕ), D.Infinite →
    ∃ i, {n ∈ D | h n < s.g i (p n)}.Infinite

def scaleDiagonalStatement : Prop :=
  ∀ {ι : Type} [LinearOrder ι] (s : BoundingScale ι) (p : ℕ ↪ ℕ)
    (levels : ℕ → Set ℕ) (threshold : ι → ℕ → ℕ),
    (∀ n, (levels n).Infinite) →
    ∃ (δ : ι) (row value : ℕ → ℕ), StrictMono row ∧
      (∀ l, value l ∈ levels (row l) ∧ value l < s.g δ (p (row l))) ∧
      ∀ i < δ, ∃ L, ∀ l ≥ L, threshold i (row l) ≤ value l

end TopologyChallenge.BernerJuhasz
