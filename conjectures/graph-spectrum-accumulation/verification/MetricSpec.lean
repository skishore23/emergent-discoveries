import PointSpec
import AsymptoticSpectrumDistance.Section2.Basic

/-! Statement-first draft for the original spectral-distance conjecture.
This target uses the authors' bundled finite graphs, cohomomorphisms, and metric.
-/

namespace SpectralAccumulation

open AsymptoticSpectrumGraphs AsymptoticSpectrumDistance SimpleGraph
open scoped BigOperators

noncomputable def fracCover (G : Graph) : ℝ :=
  AsymptoticSpectrumGraphs.chibar_spectralPoint.eval G

noncomputable def gapSum (G : Graph) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, (fracCover G - 1) ^ j

/-- The sole theorem imported in the mathematical manuscript for strict separation.
It is an explicit hypothesis of the checked assembly, with no axiom declaration. -/
def TardifConeFormula : Prop :=
  ∀ G : Graph, (∃ a b : G.V, G.graphᶜ.Adj a b) →
    ∀ r : ℕ, 0 < r → fracCover (confusabilityCone G r) = fracCover G + 1 / gapSum G r

noncomputable def statement : Prop :=
  ∀ G : Graph, (∃ a b : G.V, G.graphᶜ.Adj a b) →
    ∀ r : ℕ, 0 < r →
      G.Cohom (confusabilityCone G (r + 1)) ∧
      (confusabilityCone G (r + 1)).Cohom (confusabilityCone G r) ∧
      (1 : ℝ) / gapSum G r ≤ asympSpecDistance (confusabilityCone G r) G ∧
      asympSpecDistance (confusabilityCone G r) G ≤ fracCover G / r

def scopeStatement : Prop :=
  ∀ G : Graph, (∃ a b : G.V, G.graphᶜ.Adj a b) ↔
    ∃ H : ℕ → Graph, ConvergesTo H G ∧
      (∀ i, 0 < asympSpecDistance (H i) G) ∧
      (∀ i j, i ≠ j → 0 < asympSpecDistance (H i) (H j))

def isolationStatement : Prop :=
  ∀ G : Graph, (¬ ∃ a b : G.V, G.graphᶜ.Adj a b) →
    ∀ H : Graph, 0 < asympSpecDistance G H → 1 ≤ asympSpecDistance G H

end SpectralAccumulation
