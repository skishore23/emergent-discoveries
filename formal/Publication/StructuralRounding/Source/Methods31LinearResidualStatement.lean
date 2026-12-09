import Publication.StructuralRounding.Source.Methods27Coordinates
import Publication.StructuralRounding.Source.Methods13Source

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.LinearResidual

open MiddleBoundary (Walk)
open scoped BigOperators

def RetainedReach {α : Type} (A : α → α → Prop) (keep : α → Prop) (x y : α) : Prop :=
  Walk A keep x y

def Blocked {N : ℕ} (A : Fin N → Fin N → Prop) (D : Finset (Fin N)) (x y : Fin N) : Prop :=
  ¬ RetainedReach A (fun z => z ∉ D) x y

def SetCut {N : ℕ} (A : Fin N → Fin N → Prop) (D : Finset (Fin N))
    (sources targets : Finset (Fin N)) : Prop :=
  ∀ x ∈ sources, ∀ y ∈ targets, Blocked A D x y

def LinearCutOn {N : ℕ} (A : Fin N → Fin N → Prop) (D : Finset (Fin N))
    (s v t : Fin N) : Prop :=
  s ∉ D ∧ v ∉ D ∧ t ∉ D ∧
  Blocked A D s v ∧ Blocked A D s t ∧ Blocked A D v t

def FourBranches {N : ℕ} (A : Fin N → Fin N → Prop) (D : Finset (Fin N))
    (s t u v z : Fin N) : Prop :=
  SetCut A D {s} {t,u,v} ∨
  SetCut A D {s,v,z} {t} ∨
  SetCut A D {s,z} {t,u} ∨
  ((v ∈ D ∧ Blocked A D s t) ∨ LinearCutOn A D s v t)

def ExactRepair {N d : ℕ} (w : Fin N → Word d) (q : Word d) (D : Finset (Fin N)) : Prop :=
  ∃ f, repaired w q f ∧ ∀ x, f x = none ↔ x ∈ D

def TwoMarkDag {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t u v z : Fin N) : Prop :=
  ([s,t,u,v,z] : List (Fin N)).Nodup ∧ literalGuard w q s t ∧
  (∀ x y, Mixed.directedGap 3 w x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = z)) ∧
  (∃ rank : Fin N → ℕ, ∀ x y, projected w x y → rank x < rank y)

def NativeFourBranchExact : Prop :=
  ∀ (N d : ℕ) (w : Fin N → Word d) (q : Word d) (s t u v z : Fin N),
    TwoMarkDag w q s t u v z →
    ∀ (D : Finset (Fin N)), s ∉ D → t ∉ D →
      (ExactRepair w q D ↔ FourBranches (Mixed.directedGap 2 w) D s t u v z)

def RepairWithin {N d : ℕ} (w : Fin N → Word d) (q : Word d) (s t : Fin N)
    (p : Fin N → ℚ) (budget : ℚ) : Prop :=
  ∃ D : Finset (Fin N), s ∉ D ∧ t ∉ D ∧
    discardPrice p D ≤ budget ∧ ExactRepair w q D

def NativeFourBranchBudget : Prop :=
  ∀ (N d : ℕ) (w : Fin N → Word d) (q : Word d) (s t u v z : Fin N),
    TwoMarkDag w q s t u v z →
    ∀ (p : Fin N → ℚ), (∀ x, 0 < p x) → ∀ budget : ℚ,
      (RepairWithin w q s t p budget ↔
        ∃ D : Finset (Fin N), s ∉ D ∧ t ∉ D ∧ discardPrice p D ≤ budget ∧
          FourBranches (Mixed.directedGap 2 w) D s t u v z)

open OrderedCut (Vertex Arcs avoidsBackwards)

def sourceKept {n : ℕ} (D : Finset (Fin n)) : Vertex n → Prop
  | .inl _ => True
  | .inr x => x ∉ D

def SourceWalkAgreement : Prop :=
  ∀ (n : ℕ) (G : Arcs n) (D : Finset (Fin n)),
    avoidsBackwards G D ↔ ∀ a b : Fin 3, b < a →
      ¬ RetainedReach G (sourceKept D) (.inl a) (.inl b)

def SourceDag {n : ℕ} (G : Arcs n) : Prop :=
  ∃ rank : Vertex n → ℕ,
    (∀ x y, G x y → rank x < rank y) ∧
    (∀ a b : Fin 3, b < a → rank (.inl a) < rank (.inl b))

abbrev Skeleton (n : ℕ) := Vertex n ⊕ Bool

def firstTerminal (n : ℕ) : Skeleton n := .inl (.inl 2)
def middleTerminal (n : ℕ) : Skeleton n := .inl (.inl 1)
def lastTerminal (n : ℕ) : Skeleton n := .inl (.inl 0)
def leftPort (n : ℕ) : Skeleton n := .inr false
def rightPort (n : ℕ) : Skeleton n := .inr true

def ordinarySkeleton {n : ℕ} (G : Arcs n) : Skeleton n → Skeleton n → Prop
  | .inl x, .inl y => G x y
  | .inl x, .inr false => x = .inl 2
  | .inr true, .inl y => y = .inl 0
  | _, _ => False

def skeletonAxis {n : ℕ} : Skeleton n → Fin 7
  | .inl (.inl a) => ([5,3,0] : List (Fin 7)).getD a.val 0
  | .inl (.inr _) => 0
  | .inr false => 0
  | .inr true => 6

def ordinaryLength {n : ℕ} (x y : Skeleton n) : ℕ :=
  2 + (4 * ((skeletonAxis y).val + 7 - (skeletonAxis x).val) + 5) % 7

abbrev SkeletonEdge {n : ℕ} (G : Arcs n) :=
  {e : Skeleton n × Skeleton n // ordinarySkeleton G e.1 e.2}

abbrev ResidualToken {n : ℕ} (G : Arcs n) :=
  Skeleton n ⊕ (Σ e : SkeletonEdge G, Fin (ordinaryLength e.val.1 e.val.2 - 1))

def residualAxis {n : ℕ} {G : Arcs n} : ResidualToken G → Fin 7
  | .inl x => skeletonAxis x
  | .inr ⟨e,i⟩ => Fin.ofNat 7 ((skeletonAxis e.val.1).val + 2*(i.val+1))

def residualMark {n : ℕ} {G : Arcs n} (x y : ResidualToken G) : Prop :=
  (x = .inl (leftPort n) ∧ y = .inl (middleTerminal n)) ∨
  (x = .inl (middleTerminal n) ∧ y = .inl (rightPort n))

def residualOrdinary {n : ℕ} (G : Arcs n) (x y : ResidualToken G) : Prop :=
  ∃ e : SkeletonEdge G, consecutive
    ([.inl e.val.1] ++ List.ofFn (fun i => Sum.inr ⟨e,i⟩) ++ [.inl e.val.2]) x y

def residualHost {n : ℕ} (G : Arcs n) (x y : ResidualToken G) : Prop :=
  residualOrdinary G x y ∨ residualMark x y

def coreOf {n N : ℕ} {G : Arcs n} (enc : ResidualToken G ≃ Fin N) : Fin n ↪ Fin N where
  toFun x := enc (.inl (.inl (.inr x)))
  inj' := fun _ _ h => Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (enc.injective h)))

def residualPrice {n : ℕ} {G : Arcs n} (p : Fin n → ℚ) : ResidualToken G → ℚ
  | .inl (.inl (.inr x)) => p x
  | _ => discardPrice p Finset.univ + 1

def NativeLinearDagBudgetTransport : Prop :=
  ∀ (n : ℕ) (G : Arcs n), SourceDag G →
    ∀ (p : Fin n → ℚ), (∀ x, 0 < p x) →
    ∃ (N : ℕ) (enc : ResidualToken G ≃ Fin N) (w : Fin N → Word (N*N+1)) (q : Word (N*N+1)),
      let s := enc (.inl (firstTerminal n))
      let t := enc (.inl (lastTerminal n))
      let u := enc (.inl (leftPort n))
      let v := enc (.inl (middleTerminal n))
      let z := enc (.inl (rightPort n))
      let H (x y : Fin N) := residualHost G (enc.symm x) (enc.symm y)
      let price (x : Fin N) := residualPrice (G := G) p (enc.symm x)
      let cap := discardPrice p Finset.univ
      w = literalWord H (fun x => residualAxis (enc.symm x)) s t ∧ q = literalOutside N ∧
      TwoMarkDag w q s t u v z ∧ (∀ x, 0 < price x) ∧
      (∀ x y, projected w x y ↔ H x y) ∧
      (∀ x y, Mixed.directedGap 2 w (enc x) (enc y) ↔ residualOrdinary G x y) ∧
      (∀ D : Finset (Fin n), avoidsBackwards G D →
        ExactRepair w q (D.map (coreOf enc)) ∧
          discardPrice price (D.map (coreOf enc)) = discardPrice p D) ∧
      (∀ E : Finset (Fin N), s ∉ E → t ∉ E → discardPrice price E ≤ cap →
        ExactRepair w q E →
          ∃ D : Finset (Fin n), avoidsBackwards G D ∧ E = D.map (coreOf enc) ∧
            discardPrice price E = discardPrice p D) ∧
      (∀ budget : ℚ, budget ≤ cap →
        (RepairWithin w q s t price budget ↔
          ∃ D : Finset (Fin n), avoidsBackwards G D ∧ discardPrice p D ≤ budget))

#check SourceWalkAgreement
#check NativeFourBranchExact
#check NativeFourBranchBudget
#check NativeLinearDagBudgetTransport
#print axioms NativeLinearDagBudgetTransport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.LinearResidual
