import GameReductionSpec

namespace TopologyChallenge.BernerJuhasz

def ConvergesAsSet {X : Type} [TopologicalSpace X] (S : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → (S \ U).Finite

def DenseConvergentSets (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : DenseMove X, ∀ x : X, ∃ S : Set X, S ⊆ D.val ∧ S.Infinite ∧ ConvergesAsSet S x

def AlphaTwo (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (sequences : ℕ → Set X),
    (∀ k, (sequences k).Infinite ∧ ConvergesAsSet (sequences k) x) →
    ∃ S : Set X, ConvergesAsSet S x ∧ ∀ k, (S ∩ sequences k).Infinite

def firstDefeatStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Countable X] [Nonempty X],
    DenseConvergentSets X → AlphaTwo X → ∀ strategy : FirstStrategy X,
      ∃ play : ℕ → Round X, FollowsFirst strategy play ∧ SecondWins play

def conditionalGameStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Countable X] [Nonempty X],
    DenseConvergentSets X → AlphaTwo X → LacksCountablePiBase X → Undetermined X

end TopologyChallenge.BernerJuhasz
