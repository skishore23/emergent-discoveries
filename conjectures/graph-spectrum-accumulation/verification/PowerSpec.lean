import ConeSpec
import AsymptoticSpectrumDistance.Prerequisites.AsymptoticSpectrumGraphs.GraphOperations
import AsymptoticSpectrumDistance.Prerequisites.Cohomomorphism

namespace SpectralAccumulation

open SimpleGraph

/-- The covering list contains every band word. The consequent is an actual
cohomomorphism between the original strong powers in the authors' library. -/
def powerStatement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (a b : V) (r n m : ℕ),
    Gᶜ.Adj a b →
    ∀ cuts : Fin m → Fin n → Fin (r + 1),
      (∀ w : Fin n → ConeVertex V r, ∃ j, ∀ i, Band (w i) ≠ (cuts j i).val) →
      Cohom (strongPower (cone Gᶜ r)ᶜ n)
        (ShannonCapacity.strongProduct (⊥ : SimpleGraph (Fin m)) (strongPower G n))

/-- The integer comparison counts bad lists of cuts against all lists. -/
def countedPowerStatement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (a b : V) (r n m : ℕ),
    Gᶜ.Adj a b →
    (r + 1) ^ n * ((r + 1) ^ n - r ^ n) ^ m < ((r + 1) ^ n) ^ m →
    Cohom (strongPower (cone Gᶜ r)ᶜ n)
      (ShannonCapacity.strongProduct (⊥ : SimpleGraph (Fin m)) (strongPower G n))

end SpectralAccumulation
