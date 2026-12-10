import TreeRefinementSpec

namespace TopologyChallenge.BernerJuhasz

open Set

structure CutoffInput (X : Type) (ι : Type*) [LinearOrder ι] (base : TopologicalSpace X) where
  core : Set (Set X)
  generator : ι → Set X
  cutoff : ι → X → Set X
  generated : base = TopologicalSpace.generateFrom (core ∪ range generator)
  countablyBounded : ∀ f : ℕ → ι, ∃ δ, ∀ n, f n ≤ δ
  initialBound : ∀ (δ : ι) (f : {i : ι // i < δ} → ℕ → ℕ),
    ∃ g : ℕ → ℕ, ∀ i, ∃ N, ∀ n ≥ N, f i n ≤ g n
  captures : ∀ {S : Set X} {x : X}, S.Infinite → @ConvergesAsSet X base S x →
    ∃ i, (S ∩ cutoff i x).Infinite
  grows : ∀ {i j : ι}, i ≤ j → ∀ x, (cutoff i x \ cutoff j x).Finite
  respectsCore : ∀ i U, U ∈ core → ∀ x ∈ U, (cutoff i x \ U).Finite
  respectsIndex : ∀ i x, x ∈ generator i → (cutoff i x \ generator i).Finite

def cutoffAmalgamationStatement : Prop :=
  ∀ (X : Type) (ι : Type*) [LinearOrder ι] (base : TopologicalSpace X),
    CutoffInput X ι base → @AlphaTwo X base

end TopologyChallenge.BernerJuhasz
