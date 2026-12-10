import FirstStrategySpec
import Mathlib.Topology.Sequences

namespace TopologyChallenge.BernerJuhasz

def Crowded (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ¬ IsOpen ({x} : Set X)

def frechetGameStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T1Space X] [FrechetUrysohnSpace X]
    [Countable X] [Nonempty X],
    Crowded X → AlphaTwo X → LacksCountablePiBase X → Undetermined X

end TopologyChallenge.BernerJuhasz
