import Publication.Guard

namespace Publication.OrbitRegression

def state (i : Fin 4) : Bool := i.val < 2

def flipsEveryState (next : Fin 4 → Fin 4) : Prop :=
  ∀ i, state (next i) = !(state i)

def fourCycle (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | _ => 0

def inverseFourCycle (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | _ => 1

def hasInverse (next inverse : Fin 4 → Fin 4) : Prop :=
  (∀ i, inverse (next i) = i) ∧ (∀ i, next (inverse i) = i)

/-- The first two links are identities. A valid last link switches all slots. -/
def badUniversalClaim : Prop :=
  ∀ next inverse, hasInverse next inverse → flipsEveryState next →
    ∀ i, next (next i) = i

def counterexample : Prop := ¬ badUniversalClaim

theorem falseUniversal : counterexample := by
  intro h
  have hinv : hasInverse fourCycle inverseFourCycle := by
    unfold hasInverse
    decide
  have hstates : flipsEveryState fourCycle := by
    unfold flipsEveryState
    decide
  have hperiod := h fourCycle inverseFourCycle hinv hstates 0
  exact (by decide : fourCycle (fourCycle 0) ≠ 0) hperiod

end Publication.OrbitRegression

#publication_check Publication.OrbitRegression.falseUniversal :
  Publication.OrbitRegression.counterexample
