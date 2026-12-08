import PowerSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace SpectralAccumulation

noncomputable def trialCount (r n : ℕ) : ℕ :=
  ⌈((r + 1 : ℕ) : ℝ) ^ n / (r : ℝ) ^ n * n * Real.log (r + 1 : ℕ)⌉₊ + 1

def trialStatement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (a b : V) (r n : ℕ),
    0 < r → Gᶜ.Adj a b →
    Cohom (SimpleGraph.strongPower (cone Gᶜ r)ᶜ n)
      (ShannonCapacity.strongProduct (⊥ : SimpleGraph (Fin (trialCount r n)))
        (SimpleGraph.strongPower G n))

end SpectralAccumulation
