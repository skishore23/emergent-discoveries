import Publication.StructuralRounding.Source.Methods35FractionalResidualStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open SeparatedMarks (FourArcs ThreeRequests)
open FractionalResidual (OrdinaryPathLP)

abbrev ChainCore (l k r : ℕ) :=
  Fin l ⊕ (Fin (k+1) ⊕ (Fin k ⊕ Fin r))

structure Attachments (l k r : ℕ) where
  enter : Fin l → Fin (k+1) → Prop
  exitTo : Fin (k+1) → Fin r → Prop
  intoHinge : Fin (k+1) → Fin k → Prop
  outOfHinge : Fin k → Fin (k+1) → Prop

def LocalForward {l k r : ℕ} (A : Attachments l k r) : Prop :=
  (∀ i j, A.intoHinge i j → j.val = i.val ∨ j.val = i.val+1) ∧
  (∀ j i, A.outOfHinge j i → i.val = j.val+1 ∨ i.val = j.val+2)

def chainArc {l k r : ℕ} (A : Attachments l k r) :
    (Fin 4 ⊕ ChainCore l k r) → (Fin 4 ⊕ ChainCore l k r) → Prop
  | .inl i, .inr (.inl _) => i = 0
  | .inl i, .inr (.inr (.inr (.inl _))) => i = 1
  | .inr (.inr (.inr (.inl _))), .inl i => i = 2
  | .inr (.inr (.inr (.inr _))), .inl i => i = 3
  | .inr (.inl x), .inr (.inr (.inl p)) => A.enter x p
  | .inr (.inr (.inl p)), .inr (.inr (.inr (.inr y))) => A.exitTo p y
  | .inr (.inr (.inl p)), .inr (.inr (.inr (.inl h))) => A.intoHinge p h
  | .inr (.inr (.inr (.inl h))), .inr (.inr (.inl p)) => A.outOfHinge h p
  | _, _ => False

def sourceGraph {l k r n : ℕ} (A : Attachments l k r)
    (enc : ChainCore l k r ≃ Fin n) : FourArcs n :=
  fun x y => chainArc A (x.map id enc.symm) (y.map id enc.symm)

def thirdMass {n : ℕ} (mass : Fin n → Fin 4) (i : Fin n) : ℚ :=
  ((mass i).val : ℚ) / 3

def SevenCovers {n : ℕ} (G : FourArcs n) (mass : Fin n → Fin 4) : Prop :=
  ∃ D : Fin 7 → Finset (Fin n),
    (∀ j, ThreeRequests G (D j)) ∧
    ∀ i, (Finset.univ.filter (fun j => i ∈ D j)).card ≤ 3 * (mass i).val

def AllThirdsChainSeven : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    LocalForward A →
    ∀ mass : Fin n → Fin 4, OrdinaryPathLP (sourceGraph A enc) (thirdMass mass) →
      SevenCovers (sourceGraph A enc) mass

def IsPivot {l k r : ℕ} (x : ChainCore l k r) : Prop :=
  ∃ p : Fin (k+1), x = .inr (.inl p)

def PositiveEndpointsChainSeven : Prop :=
  ∀ (l k r n : ℕ) (A : Attachments l k r) (enc : ChainCore l k r ≃ Fin n),
    LocalForward A →
    ∀ mass : Fin n → Fin 4, (∀ i, ¬ IsPivot (enc.symm i) → mass i ≠ 0) →
      OrdinaryPathLP (sourceGraph A enc) (thirdMass mass) →
      SevenCovers (sourceGraph A enc) mass

def oneHinge : Attachments 1 1 1 where
  enter := fun _ _ => True
  exitTo := fun _ _ => True
  intoHinge := fun i _ => i.val = 0
  outOfHinge := fun _ i => i.val = 1

def FixedSchedule {n : ℕ} (G : FourArcs n) (slot : Fin n → Fin 4 → Finset (Fin 7)) : Prop :=
  (∀ i k, (slot i k).card ≤ 3 * k.val) ∧
  ∀ mass : Fin n → Fin 4, OrdinaryPathLP G (thirdMass mass) →
    ∀ j : Fin 7, ThreeRequests G (Finset.univ.filter (fun i => j ∈ slot i (mass i)))

def NoFixedScheduleOnOneHinge : Prop :=
  ∀ enc : ChainCore 1 1 1 ≃ Fin 5,
    ¬ ∃ slot : Fin 5 → Fin 4 → Finset (Fin 7), FixedSchedule (sourceGraph oneHinge enc) slot

#check AllThirdsChainSeven
#check PositiveEndpointsChainSeven
#check NoFixedScheduleOnOneHinge

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
