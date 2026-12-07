import Std

namespace RingSpec

abbrev Station (n : Nat) := Fin n

inductive Ring where
  | A | B
  deriving DecidableEq

structure Perm (n : Nat) where
  toFun : Station n → Station n
  invFun : Station n → Station n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

structure Instance (n : Nat) where
  original : Perm n
  ring : Station n → Ring
  editable : Station n → Bool
  hasA : ∃ x, ring x = Ring.A
  hasB : ∃ x, ring x = Ring.B

abbrev Swap (n : Nat) := Station n × Station n

def exchange {n : Nat} (s : Swap n) (x : Station n) : Station n :=
  if x = s.1 then s.2 else if x = s.2 then s.1 else x

def replay {n : Nat} (I : Instance n) (moves : List (Swap n)) : Station n → Station n :=
  moves.foldl (fun successor swap x => successor (exchange swap x)) I.original.toFun

def Legal {n : Nat} (I : Instance n) (moves : List (Swap n)) : Prop :=
  ∀ s ∈ moves, s.1 ≠ s.2 ∧ I.editable s.1 = true ∧ I.editable s.2 = true

def stepPower {n : Nat} (f : Station n → Station n) : Nat → Station n → Station n
  | 0, x => x
  | k + 1, x => f (stepPower f k x)

def SameOrbit {n : Nat} (p : Perm n) (x y : Station n) : Prop :=
  ∃ k, stepPower p.toFun k x = y

def Target {n : Nat} (I : Instance n) (p : Perm n) : Prop :=
  ∀ x y, SameOrbit p x y ↔ I.ring x = I.ring y

def Repair {n : Nat} (I : Instance n) (moves : List (Swap n)) (p : Perm n) : Prop :=
  Legal I moves ∧ (∀ x, p.toFun x = replay I moves x) ∧
  (∀ x, I.editable x = false → p.toFun x = I.original.toFun x) ∧ Target I p

def Feasible {n : Nat} (I : Instance n) : Prop :=
  ∃ moves p, Repair I moves p

def CycleRep {n : Nat} (p : Perm n) (x : Station n) : Prop :=
  ∀ y, SameOrbit p x y → x ≤ y

def Boundary {n : Nat} (I : Instance n) (x : Station n) : Prop :=
  I.ring x ≠ I.ring (I.original.toFun x)

def Mixed {n : Nat} (I : Instance n) (x : Station n) : Prop :=
  ∃ y, SameOrbit I.original x y ∧ I.ring x ≠ I.ring y

def CycleEditable {n : Nat} (I : Instance n) (x : Station n) : Prop :=
  ∃ y, SameOrbit I.original x y ∧ I.editable y = true

open Classical in
noncomputable def count {n : Nat} (P : Station n → Prop) : Nat :=
  ((List.finRange n).filter fun x => decide (P x)).length

noncomputable def mixedCount {n : Nat} (I : Instance n) : Nat :=
  count (fun x => CycleRep I.original x ∧ Mixed I x)

noncomputable def monoCount {n : Nat} (I : Instance n) : Nat :=
  count (fun x => CycleRep I.original x ∧ ¬ Mixed I x)

noncomputable def ringCount {n : Nat} (I : Instance n) (a : Ring) : Nat :=
  count (fun x => CycleRep I.original x ∧ ¬ Mixed I x ∧ I.ring x = a)

/-- Counts boundary pairs by their A-to-B member. -/
noncomputable def boundaryPairs {n : Nat} (I : Instance n) : Nat :=
  count (fun x => Boundary I x ∧ I.ring x = Ring.A)

noncomputable def changed {n : Nat} (I : Instance n) (p : Perm n) : Nat :=
  count (fun x => p.toFun x ≠ I.original.toFun x)

def Touched {n : Nat} (moves : List (Swap n)) (x : Station n) : Prop :=
  ∃ s ∈ moves, x = s.1 ∨ x = s.2

def Optimal {n : Nat} (I : Instance n) (swaps slots : Nat) : Prop :=
  (∀ moves p, Repair I moves p → swaps ≤ moves.length ∧ slots ≤ changed I p) ∧
  ∃ moves p, Repair I moves p ∧ moves.length = swaps ∧ changed I p = slots ∧
    ∀ x, Touched moves x ↔ p.toFun x ≠ I.original.toFun x

def MixedPins {n : Nat} (I : Instance n) : Prop :=
  (∀ x, Boundary I x → I.editable x = true) ∧
  (∀ x, CycleRep I.original x → ¬ Mixed I x → CycleEditable I x)

def UnmixedPins {n : Nat} (I : Instance n) : Prop :=
  ∀ x, CycleRep I.original x → 1 < ringCount I (I.ring x) → CycleEditable I x

def mergeSlots (k : Nat) : Nat := if 1 < k then k else 0

def statement : Prop :=
  ∀ (n : Nat) (I : Instance n),
    let t := mixedCount I
    let m := monoCount I
    let r := boundaryPairs I
    let a := ringCount I Ring.A
    let b := ringCount I Ring.B
    (0 < t → (Feasible I ↔ MixedPins I) ∧
      (MixedPins I → Optimal I (m + r + ((r - t) % 2)) (2 * r + m))) ∧
    (t = 0 → (Feasible I ↔ UnmixedPins I) ∧
      (UnmixedPins I → Optimal I ((a - 1) + (b - 1)) (mergeSlots a + mergeSlots b)))

end RingSpec
