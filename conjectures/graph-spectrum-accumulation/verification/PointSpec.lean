import RateSpec
import AsymptoticSpectrumDistance.Prerequisites.AsymptoticSpectrumGraphs.AsymptoticSpectrum

namespace SpectralAccumulation

open AsymptoticSpectrumGraphs SimpleGraph

def confusabilityCone (G : Graph) (r : ℕ) : Graph where
  V := ConeVertex G.V r
  graph := (cone G.graphᶜ r)ᶜ

def pointStatement : Prop :=
  ∀ (G : Graph) (a b : G.V), G.graphᶜ.Adj a b →
    ∀ r : ℕ, 0 < r →
      ∀ F : SpectralPoint,
        F.eval G ≤ F.eval (confusabilityCone G r) ∧
        F.eval (confusabilityCone G r) ≤ ((r + 1 : ℕ) : ℝ) / r * F.eval G

def spectrumGapStatement : Prop :=
  ∀ G : Graph,
    ((∃ a b : G.V, G.graphᶜ.Adj a b) → ∀ F : SpectralPoint, 2 ≤ F.eval G) ∧
    ((¬ ∃ a b : G.V, G.graphᶜ.Adj a b) →
      (∀ F : SpectralPoint, F.eval G = 0) ∨ ∀ F : SpectralPoint, F.eval G = 1)

end SpectralAccumulation
