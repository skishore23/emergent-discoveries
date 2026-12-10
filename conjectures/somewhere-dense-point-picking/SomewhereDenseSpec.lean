import Mathlib.Topology.Separation.Regular

namespace TopologyChallenge.SomewhereDense

abbrev OpenOffer (X : Type) [TopologicalSpace X] :=
  { U : Set X // IsOpen U ∧ U.Nonempty }

abbrev Round (X : Type) [TopologicalSpace X] :=
  Σ U : OpenOffer X, { x : X // x ∈ U.val }

abbrev OpenStrategy (X : Type) [TopologicalSpace X] :=
  List (Round X) → OpenOffer X

abbrev PointStrategy (X : Type) [TopologicalSpace X] :=
  List (Round X) → (U : OpenOffer X) → { x : X // x ∈ U.val }

def history {X : Type} [TopologicalSpace X] (play : ℕ → Round X) (n : ℕ) :
    List (Round X) :=
  List.ofFn (fun i : Fin n => play i.val)

def FollowsOpen {X : Type} [TopologicalSpace X]
    (strategy : OpenStrategy X) (play : ℕ → Round X) : Prop :=
  ∀ n, (play n).fst = strategy (history play n)

def FollowsPoint {X : Type} [TopologicalSpace X]
    (strategy : PointStrategy X) (play : ℕ → Round X) : Prop :=
  ∀ n, (play n).snd.val = (strategy (history play n) (play n).fst).val

def OpenWins {X : Type} [TopologicalSpace X] (play : ℕ → Round X) : Prop :=
  (interior (closure (Set.range (fun n => (play n).snd.val)))).Nonempty

def Undetermined (X : Type) [TopologicalSpace X] : Prop :=
  (∀ strategy : OpenStrategy X,
    ∃ play : ℕ → Round X, FollowsOpen strategy play ∧ ¬ OpenWins play) ∧
  (∀ strategy : PointStrategy X,
    ∃ play : ℕ → Round X, FollowsPoint strategy play ∧ OpenWins play)

def statement : Prop :=
  ∃ (X : Type) (topology : TopologicalSpace X),
    letI : TopologicalSpace X := topology
    Nonempty X ∧ T1Space X ∧ RegularSpace X ∧ Undetermined X

end TopologyChallenge.SomewhereDense
