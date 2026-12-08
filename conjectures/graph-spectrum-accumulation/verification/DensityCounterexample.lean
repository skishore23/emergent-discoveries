import ShiftRank
import ShiftFiniteBound

namespace SpectralAccumulation

open AsymptoticSpectrumDistance AsymptoticSpectrumGraphs AsymptoticSpectrumInfiniteGraphs

/-- The constructed graph belongs to the paper's cardinality-bounded class. -/
theorem shiftConfusabilityCountable (m : ℕ) : Countable (shiftConfusability m).V := by
  change Countable (Fin m × {p : ℕ × ℕ // p.1 < p.2})
  infer_instance

private theorem evalDifferenceBound (G H : InfiniteGraph) (F : SpectralPointInf) :
    |F.eval G - F.eval H| ≤ asympSpecDistanceInf G H := by
  obtain ⟨g, hg⟩ := InfiniteGraph.cohom_to_edgeless G
  obtain ⟨h, hh⟩ := InfiniteGraph.cohom_to_edgeless H
  have bounded : BddAbove {x | ∃ φ : SpectralPointInf, x = |φ.eval G - φ.eval H|} := by
    refine ⟨(g : ℝ) + h, ?_⟩
    rintro _ ⟨φ, rfl⟩
    have upperG := (φ.mono_cohom _ _ hg).trans_eq (φ.normalized g)
    have upperH := (φ.mono_cohom _ _ hh).trans_eq (φ.normalized h)
    rw [abs_le]
    constructor <;> linarith [φ.nonneg G, φ.nonneg H]
  exact le_csSup bounded ⟨F, rfl⟩

/-- A fixed countable graph is at distance at least one half from every finite graph. -/
theorem finiteGraphsNotDense : densityCounterexampleStatement := by
  intro G
  let X := shiftConfusability 5
  obtain ⟨F, large⟩ := shiftSpectralLower 5 (by decide)
  let f := restrictionMap F
  let E := canonicalExtension f
  have small : E.eval X ≤ 4 := by
    apply ciSup_le
    intro s
    exact (chibar_is_max (finiteRestriction X s) f).trans (shiftFiniteBound 5 s)
  have agree : E.eval (graphToInfiniteGraph G) = F.eval (graphToInfiniteGraph G) := canonicalOnFinite f G
  have first := (le_abs_self _).trans (evalDifferenceBound X (graphToInfiniteGraph G) F)
  have second := (neg_le_abs _).trans (evalDifferenceBound X (graphToInfiniteGraph G) E)
  change (5 : ℝ) ≤ F.eval X at large
  change (1 : ℝ) / 2 ≤ asympSpecDistanceInf X (graphToInfiniteGraph G)
  linarith

end SpectralAccumulation

#print SpectralAccumulation.densityCounterexampleStatement
#check SpectralAccumulation.finiteGraphsNotDense
#print axioms SpectralAccumulation.shiftConfusabilityCountable
#print axioms SpectralAccumulation.finiteGraphsNotDense
