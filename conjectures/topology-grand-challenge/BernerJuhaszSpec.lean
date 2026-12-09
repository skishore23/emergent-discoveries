import Mathlib.Topology.Separation.Regular

namespace TopologyChallenge.BernerJuhasz

abbrev DenseMove (X : Type) [TopologicalSpace X] :=
  { D : Set X // Dense D }

abbrev Round (X : Type) [TopologicalSpace X] :=
  Σ D : DenseMove X, { x : X // x ∈ D.val }

abbrev FirstStrategy (X : Type) [TopologicalSpace X] :=
  List (Round X) → DenseMove X

abbrev SecondStrategy (X : Type) [TopologicalSpace X] :=
  List (Round X) → (D : DenseMove X) → { x : X // x ∈ D.val }

def history {X : Type} [TopologicalSpace X] (play : ℕ → Round X) (n : ℕ) :
    List (Round X) :=
  List.ofFn (fun i : Fin n => play i.val)

def FollowsFirst {X : Type} [TopologicalSpace X]
    (strategy : FirstStrategy X) (play : ℕ → Round X) : Prop :=
  ∀ n, (play n).fst = strategy (history play n)

def FollowsSecond {X : Type} [TopologicalSpace X]
    (strategy : SecondStrategy X) (play : ℕ → Round X) : Prop :=
  ∀ n, (play n).snd = strategy (history play n) (play n).fst

def SecondWins {X : Type} [TopologicalSpace X] (play : ℕ → Round X) : Prop :=
  Dense (Set.range (fun n => (play n).snd.val))

def Undetermined (X : Type) [TopologicalSpace X] : Prop :=
  (∀ strategy : FirstStrategy X,
    ∃ play : ℕ → Round X, FollowsFirst strategy play ∧ SecondWins play) ∧
  (∀ strategy : SecondStrategy X,
    ∃ play : ℕ → Round X, FollowsSecond strategy play ∧ ¬ SecondWins play)

def statement : Prop :=
  ∃ (X : Type) (topology : TopologicalSpace X),
    letI : TopologicalSpace X := topology
    Nonempty X ∧ T1Space X ∧ RegularSpace X ∧ Undetermined X

end TopologyChallenge.BernerJuhasz
