import GameReductionSpec
import Mathlib.Topology.Closure

namespace TopologyChallenge.BernerJuhasz

open Set

variable {X : Type} [TopologicalSpace X]

def responses (strategy : SecondStrategy X) (past : List (Round X)) : Set X :=
  { x | ∃ current : DenseMove X, (strategy past current).val = x }

theorem interior_responses_nonempty (strategy : SecondStrategy X) (past : List (Round X)) :
    (interior (responses strategy past)).Nonempty := by
  by_contra h
  have h_empty : interior (responses strategy past) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp h
  have hd : Dense (responses strategy past)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl, h_empty, compl_empty]
  let current : DenseMove X := ⟨_, hd⟩
  have belongs : (strategy past current).val ∈ responses strategy past :=
    ⟨current, rfl⟩
  exact (strategy past current).property belongs

noncomputable def realize (strategy : SecondStrategy X) (past : List (Round X)) (x : X) :
    DenseMove X := by
  classical
  exact if h : x ∈ responses strategy past then Classical.choose h else ⟨univ, dense_univ⟩

noncomputable def chosenRound (strategy : SecondStrategy X) (past : List (Round X)) (x : X) :
    Round X :=
  ⟨realize strategy past x, strategy past (realize strategy past x)⟩

theorem chosenRound_val (strategy : SecondStrategy X) (past : List (Round X)) {x : X}
    (h : x ∈ responses strategy past) : (chosenRound strategy past x).snd.val = x := by
  classical
  change (strategy past (realize strategy past x)).val = x
  rw [realize, dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def representative (strategy : SecondStrategy X) : List X → List (Round X)
  | [] => []
  | x :: old =>
    let past := representative strategy old
    past ++ [chosenRound strategy past x]

def trace (next : List X → X) : ℕ → List X
  | 0 => []
  | n + 1 => next (trace next n) :: trace next n

theorem history_chosenRound (strategy : SecondStrategy X) (next : List X → X) (n : ℕ) :
    history (fun k => chosenRound strategy
      (representative strategy (trace next k)) (next (trace next k))) n =
      representative strategy (trace next n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history, List.ofFn_succ_last]
    change history (fun k => chosenRound strategy
      (representative strategy (trace next k)) (next (trace next k))) n ++
      [chosenRound strategy (representative strategy (trace next n)) (next (trace next n))] = _
    rw [ih]
    rfl

theorem secondDefeat : secondDefeatStatement := by
  classical
  intro X _ _ noPi strategy
  let baseSet (labels : List X) := interior (responses strategy (representative strategy labels))
  obtain ⟨avoid, hOpen, hNonempty, hMiss⟩ :=
    noPi (range baseSet) (Set.countable_range baseSet) (by
      rintro _ ⟨labels, rfl⟩
      exact ⟨isOpen_interior, interior_responses_nonempty strategy _⟩)
  have forEvery (labels : List X) :
      ∃ x ∈ baseSet labels, x ∉ avoid :=
    Set.not_subset.mp (hMiss _ ⟨labels, rfl⟩)
  let next (labels : List X) := Classical.choose (forEvery labels)
  have nextInterior (labels : List X) : next labels ∈ baseSet labels :=
    (Classical.choose_spec (forEvery labels)).1
  have nextAvoids (labels : List X) : next labels ∉ avoid :=
    (Classical.choose_spec (forEvery labels)).2
  let play (n : ℕ) :=
    chosenRound strategy (representative strategy (trace next n)) (next (trace next n))
  refine ⟨play, ?_, ?_⟩
  · intro n
    rw [history_chosenRound strategy next n]
    rfl
  · intro hd
    obtain ⟨x, hx, ⟨n, hn⟩⟩ := hd.inter_open_nonempty avoid hOpen hNonempty
    have hv : (play n).snd.val = next (trace next n) :=
      chosenRound_val strategy _ (interior_subset (nextInterior _))
    change (play n).snd.val = x at hn
    apply nextAvoids (trace next n)
    rwa [← hv, hn]

#print axioms secondDefeat

end TopologyChallenge.BernerJuhasz
