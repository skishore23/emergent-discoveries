import BernerJuhaszSpec
import Mathlib.Logic.Equiv.List

namespace TopologyChallenge.BernerJuhasz

def LacksCountablePiBase (X : Type) [TopologicalSpace X] : Prop :=
  ∀ B : Set (Set X), B.Countable →
    (∀ U ∈ B, IsOpen U ∧ U.Nonempty) →
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ U ∈ B, ¬ U ⊆ V

def secondDefeatStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Countable X],
    LacksCountablePiBase X → ∀ strategy : SecondStrategy X,
      ∃ play : ℕ → Round X, FollowsSecond strategy play ∧ ¬ SecondWins play

end TopologyChallenge.BernerJuhasz
