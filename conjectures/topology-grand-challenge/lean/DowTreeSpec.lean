import ScaleDiagonalSpec
import CutoffAmalgamationSpec
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Infix

namespace TopologyChallenge.BernerJuhasz.DowTree

open Set

abbrev Node := List ℕ

def cone (t : Node) : Set Node := {u | t <:+ u}

def rank : Node → ℕ
  | [] => 0
  | j :: t => Nat.pair j (rank t) + 1

def legal (g : ℕ → ℕ) : Set Node :=
  {u | ∀ (j : ℕ) (t : Node), (j :: t) <:+ u → j ≠ g (rank t)}

def core : Set (Set Node) := range cone ∪ range (fun t => (cone t)ᶜ)

@[instance_reducible]
def base {ι : Type} [LinearOrder ι] (s : BoundingScale ι) : TopologicalSpace Node :=
  TopologicalSpace.generateFrom (core ∪ range (fun i => legal (s.g i)))

def cutoff (g : ℕ → ℕ) (t : Node) : Set Node :=
  {u | ∃ j : ℕ, u ∈ cone (j :: t) ∧ rank u < g (rank (j :: t))}

def dowTreeStatement : Prop :=
  ∀ {ι : Type} [LinearOrder ι] (s : BoundingScale ι),
    let τ := refined (base s) cone
    @T1Space Node τ ∧ @RegularSpace Node τ ∧ @FrechetUrysohnSpace Node τ ∧
    @AlphaTwo Node τ ∧ @Crowded Node τ ∧ @LacksCountablePiBase Node τ

end TopologyChallenge.BernerJuhasz.DowTree
