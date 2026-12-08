import AsymptoticSpectrumDistance.Prerequisites.AsymptoticSpectrumInfiniteGraphs.AsympSpecDistanceInf

namespace SpectralAccumulation

open AsymptoticSpectrumDistance AsymptoticSpectrumGraphs AsymptoticSpectrumInfiniteGraphs

abbrev ShiftVertex := {p : ℕ × ℕ // p.1 < p.2}

def shiftGraph : SimpleGraph ShiftVertex where
  Adj a b := a.val.2 = b.val.1 ∨ b.val.2 = a.val.1
  symm _ _ h := h.symm
  loopless := ⟨fun a h => (Nat.ne_of_gt a.property) (h.elim id id)⟩

def distinguishability (m : ℕ) : SimpleGraph (Fin m × ShiftVertex) where
  Adj a b := a.1 ≠ b.1 ∧ shiftGraph.Adj a.2 b.2
  symm _ _ h := ⟨h.1.symm, shiftGraph.symm h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def shiftConfusability (m : ℕ) : InfiniteGraph where
  V := Fin m × ShiftVertex
  graph := (distinguishability m)ᶜ
  cliqueCover_finite := ⟨m, Prod.fst, fun a b equal => by
    by_cases h : a = b
    · exact Or.inl h
    · exact Or.inr ⟨h, fun diff => diff.1 equal⟩⟩

/-- A positive uniform-distance certificate against every finite graph in the original metric. -/
def densityCounterexampleStatement : Prop :=
  ∀ G : Graph, (1 : ℝ) / 2 ≤ asympSpecDistanceInf (shiftConfusability 5) (graphToInfiniteGraph G)

end SpectralAccumulation
