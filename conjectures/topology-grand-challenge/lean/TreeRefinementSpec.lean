import FrechetBridgeSpec
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Separation.CompletelyRegular

namespace TopologyChallenge.BernerJuhasz

open Set

def limitHull {X : Type} (base : TopologicalSpace X) (A : Set X) : Set X :=
  A ∪ {x | ∃ I : Set X, I ⊆ A ∧ I.Infinite ∧ @ConvergesAsSet X base I x}

def ancestors {X : Type} (cone : X → Set X) (I : Set X) : Set X :=
  {u | (I ∩ cone u).Nonempty}

def blocked {X : Type} (base : TopologicalSpace X) (cone : X → Set X) (A : Set X) :
    Set X :=
  ⋃ u ∈ limitHull base A, cone u

@[instance_reducible]
def refined {X : Type} (base : TopologicalSpace X) (cone : X → Set X) :
    TopologicalSpace X :=
  TopologicalSpace.generateFrom
    ({U | @IsClopen X base U} ∪ range (fun A => (blocked base cone A)ᶜ))

structure RefinementInput (X : Type) (base : TopologicalSpace X) (cone : X → Set X) :
    Prop where
  zeroDimensional : @ZeroDimensionalSpace X base
  t1 : @T1Space X base
  coneClopen : ∀ u, @IsClopen X base (cone u)
  selfMem : ∀ u, u ∈ cone u
  antisymm : ∀ {u v}, u ∈ cone v → v ∈ cone u → u = v
  ancestorsConverge : ∀ {I : Set X} {x : X},
    @ConvergesAsSet X base I x → @ConvergesAsSet X base (ancestors cone I) x
  hullIdempotent : ∀ A, limitHull base (limitHull base A) = limitHull base A

def treeRefinementStatement : Prop :=
  ∀ (X : Type) (base : TopologicalSpace X) (cone : X → Set X),
    RefinementInput X base cone →
    let τ := refined base cone
    τ ≤ base ∧ (∀ I x, @ConvergesAsSet X τ I x ↔ @ConvergesAsSet X base I x) ∧
    @T1Space X τ ∧ @RegularSpace X τ ∧ @FrechetUrysohnSpace X τ

end TopologyChallenge.BernerJuhasz
