import Publication.StructuralRounding.Source.Methods41Rounding
import Publication.StructuralRounding.Source.Methods36Transport

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open scoped BigOperators
open SeparatedMarks FractionalResidual LinearResidual

def TypedProductLaw : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    let G := sourceGraph A enc
    (∀ D : Finset (Fin n), ThreeRequests G D ↔
      ∀ S, Triple A enc S → ∃ i ∈ S, i ∈ D) ∧
    (∀ x : Fin n → ℚ, OrdinaryPathLP G x ↔
      (∀ i, 0 ≤ x i) ∧ ∀ S, Triple A enc S → 1 ≤ ∑ i ∈ S, x i) ∧
    (∀ x : Fin n → ℚ, OrdinaryPathLP G x → RationalCutDistribution G x)

/-- The original separated two-mark guard without its projected-rank conjunct. -/
def SeparatedTwoMarkGuard {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t u a b z : Fin N) : Prop :=
  ([s,t,u,a,b,z] : List (Fin N)).Nodup ∧ literalGuard w q s t ∧
    ∀ x y, Mixed.directedGap 3 w x y ↔ (x = u ∧ y = a) ∨ (x = b ∧ y = z)

def TypedProductLiteralLaw : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n)
    (p : Fin n → ℚ), (∀ i, 0 ≤ p i) →
    let G := sourceGraph A enc
    ∃ (N : ℕ) (e : SeparatedMarks.Token G ≃ Fin N)
      (w : Fin N → Word (N*N+1)) (q : Word (N*N+1)),
      let s := e (.inl (baseTerminal n 0))
      let t := e (.inl (baseTerminal n 3))
      let u := e (.inl (SeparatedMarks.leftPort n))
      let a := e (.inl (baseTerminal n 1))
      let b := e (.inl (baseTerminal n 2))
      let z := e (.inl (SeparatedMarks.rightPort n))
      let H := fun i j => SeparatedMarks.host G (e.symm i) (e.symm j)
      let c := core e
      let price := fun i => nativePrice p (e.symm i)
      let cap := discardPrice p Finset.univ
      w = literalWord H (fun i => tokenAxis (e.symm i)) s t ∧ q = literalOutside N ∧
      SeparatedTwoMarkGuard w q s t u a b z ∧
      (∀ i j, projected w i j ↔ H i j) ∧
      (∀ i j, Mixed.directedGap 2 w (e i) (e j) ↔ nativeOrdinary G i j) ∧
      (∀ i, price (c i) = p i) ∧
      (∀ i, (∀ j, c j ≠ i) → price i = cap+1) ∧
      (∀ D : Finset (Fin n),
        s ∉ D.map c ∧ t ∉ D.map c ∧
        (ExactRepair w q (D.map c) ↔ ThreeRequests G D) ∧
        discardPrice price (D.map c) = discardPrice p D) ∧
      (∀ F : Finset (Fin N), s ∉ F → t ∉ F → discardPrice price F ≤ cap →
        ExactRepair w q F → ∃ D, ThreeRequests G D ∧ F = D.map c ∧
          discardPrice price F = discardPrice p D) ∧
      (∀ budget : ℚ, RepairWithin w q s t price budget ↔
        ∃ D, ThreeRequests G D ∧ discardPrice p D ≤ budget) ∧
      FractionalMaps G p w q c price ∧
      (∀ budget : ℚ, (∃ x, OrdinaryPathLP G x ∧ massCost p x ≤ budget) ↔
        ∃ y, fracNativeCover w q y ∧ massCost price y ≤ budget)

#check TypedProductLaw
#check SeparatedTwoMarkGuard
#check TypedProductLiteralLaw

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
