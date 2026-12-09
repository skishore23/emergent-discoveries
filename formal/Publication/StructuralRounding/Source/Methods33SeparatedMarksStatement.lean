import Publication.StructuralRounding.Source.Methods31LinearResidualStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open scoped BigOperators
open LinearResidual (RetainedReach Blocked ExactRepair RepairWithin)

abbrev FourVertex (n : ℕ) := Fin 4 ⊕ Fin n
abbrev FourArcs (n : ℕ) := FourVertex n → FourVertex n → Prop

def kept {n : ℕ} (D : Finset (Fin n)) : FourVertex n → Prop
  | .inl _ => True
  | .inr x => x ∉ D

/-- The terminal order is source, first inner, second inner, sink. -/
def ThreeRequests {n : ℕ} (G : FourArcs n) (D : Finset (Fin n)) : Prop :=
  (¬ RetainedReach G (kept D) (.inl 0) (.inl 2)) ∧
  (¬ RetainedReach G (kept D) (.inl 0) (.inl 3)) ∧
  (¬ RetainedReach G (kept D) (.inl 1) (.inl 3))

def ForwardDag {n : ℕ} (G : FourArcs n) : Prop :=
  ∃ rank : FourVertex n → ℕ,
    (∀ x y, G x y → rank x < rank y) ∧
    ∀ i j : Fin 4, i < j → rank (.inl i) < rank (.inl j)

def coloredHost {n : ℕ} (E : Fin n → Fin n → Prop) (color : Fin n → Fin 3) :
    FourArcs n
  | .inl i, .inr x => (i = 0 ∧ color x = 0) ∨ (i = 1 ∧ color x = 1)
  | .inr x, .inl i => (color x = 1 ∧ i = 2) ∨ (color x = 2 ∧ i = 3)
  | .inr x, .inr y => E x y ∧ color x < color y
  | .inl _, .inl _ => False

def TripartiteThreeRequests : Prop :=
  ∀ (n : ℕ) (E : Fin n → Fin n → Prop) (color : Fin n → Fin 3),
    (∀ x y, E x y ↔ E y x) →
    (∀ x y, E x y → color x ≠ color y) →
    ForwardDag (coloredHost E color) ∧
    ∀ D : Finset (Fin n), graphCover E D ↔ ThreeRequests (coloredHost E color) D

def SeparatedTwoMarkDag {N d : ℕ} (w : Fin N → Word d) (q : Word d)
    (s t u a b z : Fin N) : Prop :=
  ([s,t,u,a,b,z] : List (Fin N)).Nodup ∧ literalGuard w q s t ∧
  (∀ x y, Mixed.directedGap 3 w x y ↔ (x = u ∧ y = a) ∨ (x = b ∧ y = z)) ∧
  (∃ rank : Fin N → ℕ, ∀ x y, projected w x y → rank x < rank y)

def NativeSeparatedExact : Prop :=
  ∀ (N d : ℕ) (w : Fin N → Word d) (q : Word d) (s t u a b z : Fin N),
    SeparatedTwoMarkDag w q s t u a b z → ∀ D : Finset (Fin N), s ∉ D → t ∉ D →
    let B := Blocked (Mixed.directedGap 2 w) D
    (ExactRepair w q D ↔ B s t ∧ (B s u ∨ B a t) ∧ (B s b ∨ B z t))

abbrev Base (n : ℕ) := FourVertex n ⊕ Bool

def baseTerminal (n : ℕ) (i : Fin 4) : Base n := .inl (.inl i)
def leftPort (n : ℕ) : Base n := .inr false
def rightPort (n : ℕ) : Base n := .inr true

def baseOrdinary {n : ℕ} (G : FourArcs n) : Base n → Base n → Prop
  | .inl x, .inl y => G x y
  | .inl x, .inr false => x = .inl 0
  | .inr true, .inl y => y = .inl 3
  | _, _ => False

def baseAxis {n : ℕ} : Base n → Fin 7
  | .inl (.inl i) => ([0,3,3,5] : List (Fin 7)).getD i.val 0
  | .inl (.inr _) => 0
  | .inr false => 0
  | .inr true => 6

def trackLength {n : ℕ} (x y : Base n) : ℕ :=
  2 + (4 * ((baseAxis y).val + 7 - (baseAxis x).val) + 5) % 7

abbrev BaseEdge {n : ℕ} (G : FourArcs n) :=
  {e : Base n × Base n // baseOrdinary G e.1 e.2}

abbrev Token {n : ℕ} (G : FourArcs n) :=
  Base n ⊕ (Σ e : BaseEdge G, Fin (trackLength e.val.1 e.val.2-1))

def tokenAxis {n : ℕ} {G : FourArcs n} : Token G → Fin 7
  | .inl x => baseAxis x
  | .inr ⟨e,i⟩ => Fin.ofNat 7 ((baseAxis e.val.1).val + 2*(i.val+1))

def nativeOrdinary {n : ℕ} (G : FourArcs n) (x y : Token G) : Prop :=
  ∃ e : BaseEdge G, consecutive
    ([.inl e.val.1] ++ List.ofFn (fun i => Sum.inr ⟨e,i⟩) ++ [.inl e.val.2]) x y

def nativeMark {n : ℕ} {G : FourArcs n} (x y : Token G) : Prop :=
  (x = .inl (leftPort n) ∧ y = .inl (baseTerminal n 1)) ∨
  (x = .inl (baseTerminal n 2) ∧ y = .inl (rightPort n))

def host {n : ℕ} (G : FourArcs n) (x y : Token G) : Prop :=
  nativeOrdinary G x y ∨ nativeMark x y

def core {n N : ℕ} {G : FourArcs n} (enc : Token G ≃ Fin N) : Fin n ↪ Fin N where
  toFun x := enc (.inl (.inl (.inr x)))
  inj' := fun _ _ h => Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (enc.injective h)))

def nativePrice {n : ℕ} {G : FourArcs n} (p : Fin n → ℚ) : Token G → ℚ
  | .inl (.inl (.inr x)) => p x
  | _ => discardPrice p Finset.univ + 1

def LiteralBudgetTransport {n : ℕ} (G : FourArcs n) (p : Fin n → ℚ)
    (sourceOK : Finset (Fin n) → Prop) : Prop :=
  ∃ (N : ℕ) (enc : Token G ≃ Fin N) (w : Fin N → Word (N*N+1)) (q : Word (N*N+1)),
    let s := enc (.inl (baseTerminal n 0))
    let t := enc (.inl (baseTerminal n 3))
    let u := enc (.inl (leftPort n))
    let a := enc (.inl (baseTerminal n 1))
    let b := enc (.inl (baseTerminal n 2))
    let z := enc (.inl (rightPort n))
    let H (x y : Fin N) := host G (enc.symm x) (enc.symm y)
    let price (x : Fin N) := nativePrice p (enc.symm x)
    let cap := discardPrice p Finset.univ
    w = literalWord H (fun x => tokenAxis (enc.symm x)) s t ∧ q = literalOutside N ∧
    SeparatedTwoMarkDag w q s t u a b z ∧
    (∀ x, 0 ≤ price x) ∧ ((∀ x, 0 < p x) → ∀ x, 0 < price x) ∧
    (∀ x y, projected w x y ↔ H x y) ∧
    (∀ x y, Mixed.directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y) ∧
    (∀ D : Finset (Fin n), sourceOK D →
      ExactRepair w q (D.map (core enc)) ∧
        discardPrice price (D.map (core enc)) = discardPrice p D) ∧
    (∀ E : Finset (Fin N), s ∉ E → t ∉ E → discardPrice price E ≤ cap →
      ExactRepair w q E →
        ∃ D : Finset (Fin n), sourceOK D ∧ E = D.map (core enc) ∧
          discardPrice price E = discardPrice p D) ∧
    (∀ budget : ℚ, budget ≤ cap →
      (RepairWithin w q s t price budget ↔
        ∃ D : Finset (Fin n), sourceOK D ∧ discardPrice p D ≤ budget))

def NativeSeparatedThreeRequestTransport : Prop :=
  ∀ (n : ℕ) (G : FourArcs n), ForwardDag G →
    ∀ (p : Fin n → ℚ), (∀ x, 0 ≤ p x) → LiteralBudgetTransport G p (ThreeRequests G)

def TripartiteNativeSeparatedTransport : Prop :=
  ∀ (n : ℕ) (E : Fin n → Fin n → Prop) (color : Fin n → Fin 3),
    (∀ x y, E x y ↔ E y x) →
    (∀ x y, E x y → color x ≠ color y) →
    ∀ (p : Fin n → ℚ), (∀ x, 0 ≤ p x) →
      LiteralBudgetTransport (coloredHost E color) p (graphCover E)

#check TripartiteThreeRequests
#check NativeSeparatedExact
#check NativeSeparatedThreeRequestTransport
#check TripartiteNativeSeparatedTransport
#print axioms TripartiteNativeSeparatedTransport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
