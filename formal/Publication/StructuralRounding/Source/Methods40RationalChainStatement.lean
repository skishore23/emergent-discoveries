import Publication.StructuralRounding.Source.Methods38ThirdsChainStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open scoped BigOperators
open SeparatedMarks (FourArcs ThreeRequests)
open FractionalResidual (OrdinaryPathLP)

def RationalCutDistribution {n : ℕ} (G : FourArcs n) (x : Fin n → ℚ) : Prop :=
  ∃ (k : ℕ) (D : Fin k → Finset (Fin n)) (weight : Fin k → ℚ),
    (∀ j, 0 ≤ weight j) ∧ (∑ j, weight j) = 1 ∧
    (∀ j, ThreeRequests G (D j)) ∧
    ∀ i, (∑ j ∈ Finset.univ.filter (fun j => i ∈ D j), weight j) ≤ (4 / 3 : ℚ) * x i

def RationalChainFourThirds : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    LocalForward A →
    ∀ x : Fin n → ℚ, OrdinaryPathLP (sourceGraph A enc) x →
      RationalCutDistribution (sourceGraph A enc) x

def LowOuterChainFourThirds : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    LocalForward A →
    ∀ x : Fin n → ℚ, OrdinaryPathLP (sourceGraph A enc) x →
      (∀ i : Fin l, x (enc (.inl i)) ≤ 1 / 2) →
      (∀ j : Fin r, x (enc (.inr (.inr (.inr j)))) ≤ 1 / 2) →
      RationalCutDistribution (sourceGraph A enc) x

#check RationalChainFourThirds
#check LowOuterChainFourThirds

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
