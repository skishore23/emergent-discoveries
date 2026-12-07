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

def fixedCount (next : Fin 4 → Fin 4) : Nat :=
  (if next 0 = 0 then 1 else 0) + (if next 1 = 1 then 1 else 0) +
  (if next 2 = 2 then 1 else 0) + (if next 3 = 3 then 1 else 0)

/-- The first two links are identities. The last link is a bijection that switches all slots. -/
def optimal (next inverse : Fin 4 → Fin 4) : Prop :=
  hasInverse next inverse ∧ flipsEveryState next ∧
    ∀ alternate alternateInverse, hasInverse alternate alternateInverse →
      flipsEveryState alternate → fixedCount alternate ≤ fixedCount next

theorem fixedCount_eq_zero {next : Fin 4 → Fin 4} (h : flipsEveryState next) :
    fixedCount next = 0 := by
  have noFixed (i : Fin 4) : next i ≠ i := by
    intro fixed
    have flip := h i
    rw [fixed] at flip
    cases hs : state i <;> simp [hs] at flip
  simp [fixedCount, noFixed 0, noFixed 1, noFixed 2, noFixed 3]

def badUniversalClaim : Prop :=
  ∀ next inverse, optimal next inverse → ∀ i, next (next i) = i

def counterexample : Prop := ¬ badUniversalClaim

theorem falseUniversal : counterexample := by
  intro h
  have hinv : hasInverse fourCycle inverseFourCycle := by
    unfold hasInverse
    decide
  have hstates : flipsEveryState fourCycle := by
    unfold flipsEveryState
    decide
  have hopt : optimal fourCycle inverseFourCycle := by
    refine ⟨hinv, hstates, ?_⟩
    intro alternate _ _ ha
    simp [fixedCount_eq_zero ha]
  have hperiod := h fourCycle inverseFourCycle hopt 0
  exact (by decide : fourCycle (fourCycle 0) ≠ 0) hperiod

end Publication.OrbitRegression

#publication_check Publication.OrbitRegression.falseUniversal :
  Publication.OrbitRegression.counterexample
