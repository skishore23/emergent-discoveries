module

public import Publication.ChronologicalReplay.DepthProof

@[expose] public section

namespace ChronologicalReplay.Depth

def canUseThree : {n : ℕ} → Schedule n → Bool
  | _, .nil => true
  | _, .cons .H tail => canUseThree tail
  | n+1, .cons .A _ => n == 0

theorem canUseThree_spec {n : ℕ} (ops : Schedule n) :
    canUseThree ops = true ↔ NoEarlyA ops := by
  induction ops with
  | nil => simp [canUseThree, NoEarlyA]
  | cons op tail ih =>
    cases op with
    | H => simp [canUseThree, NoEarlyA, ih]
    | A => cases tail <;> simp [canUseThree, NoEarlyA]

/-- Exact decision on the schedule, under the source-amplitude hypotheses.
Only the chronological operation word is needed at application time. -/
def requiredWidth {n : ℕ} (ops : Schedule n) : ℕ :=
  if canUseThree ops then 3 else 4

theorem requiredWidth_exact {n : ℕ} (ops : Schedule n) (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) :
    LeastWidth ops a (requiredWidth ops) := by
  have main := sharp_depth_widths n ops a ha hb
  cases h : canUseThree ops with
  | false =>
    have bad : ¬NoEarlyA ops := fun good => by
      have := (canUseThree_spec ops).2 good
      simp [h] at this
    simpa [requiredWidth, h] using main.2 bad
  | true =>
    simpa [requiredWidth, h] using main.1 ((canUseThree_spec ops).1 h)

example : requiredWidth (.cons .H (.cons .H (.cons .A .nil))) = 3 := rfl
example : requiredWidth (.cons .H (.cons .A (.cons .H .nil))) = 4 := rfl
#print axioms requiredWidth_exact
end ChronologicalReplay.Depth
