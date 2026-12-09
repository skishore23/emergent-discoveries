import Publication.StructuralRounding.Source.Methods33SeparatedMarksStatement
import Mathlib.Data.List.Chain

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual

open scoped BigOperators
open SeparatedMarks
open LinearResidual (ExactRepair)

def Requested (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3)

def coreIndex {n : ℕ} : FourVertex n → Option (Fin n)
  | .inl _ => none
  | .inr i => some i

def walkSupport {n : ℕ} (p : List (FourVertex n)) : Finset (Fin n) :=
  (p.filterMap coreIndex).toFinset

def ForbiddenSupport {n : ℕ} (G : FourArcs n) (S : Finset (Fin n)) : Prop :=
  ∃ (a b : Fin 4) (p : List (FourVertex n)), Requested a b ∧
    List.IsChain G (.inl a :: (p ++ [.inl b])) ∧ S = walkSupport p

def OrdinaryPathLP {n : ℕ} (G : FourArcs n) (x : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ S : Finset (Fin n), ForbiddenSupport G S → 1 ≤ ∑ i ∈ S, x i

def massCost {n : ℕ} (p x : Fin n → ℚ) : ℚ := ∑ i, p i * x i

def FeasibleSourceBoundary : Prop :=
  ∀ (n : ℕ) (G : FourArcs n),
    ((∃ D, ThreeRequests G D) ↔ ∀ S, ForbiddenSupport G S → S.Nonempty) ∧
    ((∃ D, ThreeRequests G D) ↔ ∃ x, OrdinaryPathLP G x)

noncomputable def zeroExtend {n N : ℕ} (c : Fin n ↪ Fin N) (x : Fin n → ℚ)
    (i : Fin N) : ℚ :=
  ∑ j, if c j = i then x j else 0

noncomputable def auxMass {n N : ℕ} (c : Fin n ↪ Fin N) (z : Fin N → ℚ) : ℚ :=
  ∑ i ∈ Finset.univ \ Finset.univ.map c, z i

noncomputable def pushMass {n N : ℕ} (c : Fin n ↪ Fin N) (z : Fin N → ℚ)
    (j : Fin n) : ℚ := z (c j) + auxMass c z

def FractionalMaps {n N d : ℕ} (G : FourArcs n) (p : Fin n → ℚ)
    (w : Fin N → Word d) (q : Word d) (c : Fin n ↪ Fin N) (price : Fin N → ℚ) : Prop :=
  (∀ x, OrdinaryPathLP G x →
    fracNativeCover w q (zeroExtend c x) ∧ massCost price (zeroExtend c x) = massCost p x) ∧
  (∀ z, fracNativeCover w q z →
    OrdinaryPathLP G (pushMass c z) ∧
      massCost p (pushMass c z) + auxMass c z = massCost price z)

def NativeFractionalThreeRequestTransport : Prop :=
  ∀ (n : ℕ) (G : FourArcs n), ForwardDag G → (∃ D, ThreeRequests G D) →
    ∀ (p : Fin n → ℚ), (∀ i, 0 ≤ p i) →
    ∃ (N : ℕ) (enc : SeparatedMarks.Token G ≃ Fin N)
        (w : Fin N → Word (N*N+1)) (q : Word (N*N+1)),
      let s := enc (.inl (baseTerminal n 0))
      let t := enc (.inl (baseTerminal n 3))
      let u := enc (.inl (leftPort n))
      let a := enc (.inl (baseTerminal n 1))
      let b := enc (.inl (baseTerminal n 2))
      let z := enc (.inl (rightPort n))
      let H (i j : Fin N) := SeparatedMarks.host G (enc.symm i) (enc.symm j)
      let price (i : Fin N) := nativePrice p (enc.symm i)
      w = literalWord H (fun i => tokenAxis (enc.symm i)) s t ∧ q = literalOutside N ∧
      SeparatedTwoMarkDag w q s t u a b z ∧
      (∀ i j, projected w i j ↔ H i j) ∧
      (∀ i j, Mixed.directedGap 2 w (enc i) (enc j) ↔ nativeOrdinary G i j) ∧
      (∀ D : Finset (Fin n), ExactRepair w q (D.map (core enc)) ↔ ThreeRequests G D) ∧
      FractionalMaps G p w q (core enc) price ∧
      (∀ budget : ℚ,
        (∃ x, OrdinaryPathLP G x ∧ massCost p x ≤ budget) ↔
        ∃ z, fracNativeCover w q z ∧ massCost price z ≤ budget)

#check FeasibleSourceBoundary
#check NativeFractionalThreeRequestTransport
#print axioms NativeFractionalThreeRequestTransport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.FractionalResidual
