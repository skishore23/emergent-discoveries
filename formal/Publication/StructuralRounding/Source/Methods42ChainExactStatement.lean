import Publication.StructuralRounding.Source.Methods39Supports
import Publication.StructuralRounding.Source.Methods34Transport

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain

open scoped BigOperators
open SeparatedMarks
open LinearResidual (ExactRepair RepairWithin)

abbrev CoverVertex (l h r : ℕ) := Fin l ⊕ (Fin h ⊕ Fin r)

def ownerCost {l h r : ℕ} (w : CoverVertex l h r → ℚ) (C : Finset (CoverVertex l h r)) : ℚ :=
  ∑ v ∈ C, w v

structure TripartiteIncidence (l h r : ℕ) where
  lh : Fin l → Fin h → Bool
  hr : Fin h → Fin r → Bool
  lr : Fin l → Fin r → Bool

def TripartiteCover {l h r : ℕ} (E : TripartiteIncidence l h r)
    (C : Finset (CoverVertex l h r)) : Prop :=
  (∀ i j, E.lh i j = true → .inl i ∈ C ∨ .inr (.inl j) ∈ C) ∧
  (∀ j v, E.hr j v = true → .inr (.inl j) ∈ C ∨ .inr (.inr v) ∈ C) ∧
  (∀ i v, E.lr i v = true → .inl i ∈ C ∨ .inr (.inr v) ∈ C)

def incidenceCount {l h r : ℕ} (E : TripartiteIncidence l h r) : ℕ :=
  (Finset.univ.filter (fun e : Fin l × Fin h => E.lh e.1 e.2 = true)).card +
  (Finset.univ.filter (fun e : Fin h × Fin r => E.hr e.1 e.2 = true)).card +
  (Finset.univ.filter (fun e : Fin l × Fin r => E.lr e.1 e.2 = true)).card

def coverAttachments {l h r : ℕ} (E : TripartiteIncidence l h r) :
    Attachments l (2*h+l) r where
  enter i p := (∃ j, p.val = 2*j.val ∧ E.lh i j = true) ∨ p.val = 2*h+i.val
  exitTo p v := (∃ j, p.val = 2*j.val+1 ∧ E.hr j v = true) ∨
    (∃ i, p.val = 2*h+i.val ∧ E.lr i v = true)
  intoHinge p j := (∃ a : Fin h, j.val = 2*a.val) ∧ p.val = j.val
  outOfHinge j p := (∃ a : Fin h, j.val = 2*a.val) ∧ p.val = j.val+1

def coverOwner {l h r : ℕ} : CoverVertex l h r → ChainCore l (2*h+l) r
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inr (.inl ⟨2*j.val, by have hj := j.isLt; omega⟩))
  | .inr (.inr v) => .inr (.inr (.inr v))

noncomputable def coverPrice {l h r : ℕ} (w : CoverVertex l h r → ℚ)
    (x : ChainCore l (2*h+l) r) : ℚ := by
  classical
  exact if hx : ∃ v, coverOwner v = x then w (Classical.choose hx)
    else ownerCost w Finset.univ + 1

def ChainCoverTransport : Prop :=
  ∀ (l h r n : ℕ) (E : TripartiteIncidence l h r)
    (enc : ChainCore l (2*h+l) r ≃ Fin n)
    (w : CoverVertex l h r → ℚ), (∀ v, 0 ≤ w v) →
    let G := sourceGraph (coverAttachments E) enc
    let p := fun x => coverPrice w (enc.symm x)
    let U := ownerCost w Finset.univ
    n = 3*l + 4*h + r + 1 ∧ LocalForward (coverAttachments E) ∧ ForwardDag G ∧
    ∃ f : CoverVertex l h r ↪ Fin n,
      (∀ v, f v = enc (coverOwner v)) ∧
      (∀ v, p (f v) = w v) ∧
      (∀ x, (∀ v, x ≠ f v) → p x = U+1) ∧
      (∀ C, (ThreeRequests G (C.map f) ↔ TripartiteCover E C) ∧
        discardPrice p (C.map f) = ownerCost w C) ∧
      (∀ D, discardPrice p D ≤ U → ThreeRequests G D →
        ∃ C, TripartiteCover E C ∧ D = C.map f ∧ discardPrice p D = ownerCost w C)

def NativeChainCoverTransport : Prop :=
  ∀ (l h r n : ℕ) (E : TripartiteIncidence l h r)
    (enc : ChainCore l (2*h+l) r ≃ Fin n)
    (w : CoverVertex l h r → ℚ), (∀ v, 0 ≤ w v) →
    let G := sourceGraph (coverAttachments E) enc
    let p := fun x => coverPrice w (enc.symm x)
    let U := ownerCost w Finset.univ
    let N := 15 + 20*l + 26*h + 6*r + 6*incidenceCount E
    ∃ (e : SeparatedMarks.Token G ≃ Fin N) (words : Fin N → Word (N*N+1)) (q : Word (N*N+1))
      (f : CoverVertex l h r ↪ Fin N),
      let s := e (.inl (baseTerminal n 0))
      let t := e (.inl (baseTerminal n 3))
      let u := e (.inl (leftPort n))
      let a := e (.inl (baseTerminal n 1))
      let b := e (.inl (baseTerminal n 2))
      let z := e (.inl (rightPort n))
      let H := fun x y => SeparatedMarks.host G (e.symm x) (e.symm y)
      let price := fun x => nativePrice p (e.symm x)
      (∀ v, f v = core e (enc (coverOwner v))) ∧
      words = literalWord H (fun x => tokenAxis (e.symm x)) s t ∧ q = literalOutside N ∧
      SeparatedTwoMarkDag words q s t u a b z ∧
      (∀ x y, projected words x y ↔ H x y) ∧
      (∀ x y, Mixed.directedGap 2 words (e x) (e y) ↔ nativeOrdinary G x y) ∧
      (∀ v, price (f v) = w v) ∧
      (∀ x, 0 ≤ price x) ∧ ((∀ v, 0 < w v) → ∀ x, 0 < price x) ∧
      (∀ x, (∀ v, x ≠ f v) → U < price x) ∧
      (∀ C, TripartiteCover E C →
        s ∉ C.map f ∧ t ∉ C.map f ∧ ExactRepair words q (C.map f) ∧
        discardPrice price (C.map f) = ownerCost w C) ∧
      (∀ D, s ∉ D → t ∉ D → discardPrice price D ≤ U → ExactRepair words q D →
        ∃ C, TripartiteCover E C ∧ D = C.map f ∧ discardPrice price D = ownerCost w C) ∧
      (∀ budget : ℚ, budget ≤ U →
        (RepairWithin words q s t price budget ↔
          ∃ C, TripartiteCover E C ∧ ownerCost w C ≤ budget))

#check ChainCoverTransport
#check NativeChainCoverTransport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
