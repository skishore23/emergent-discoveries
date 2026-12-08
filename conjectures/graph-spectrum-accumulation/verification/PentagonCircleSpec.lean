import PentagonAlignmentSpec
import AsymptoticSpectrumDistance.Section4.CircleGraphs

namespace SpectralAccumulation.PentagonAlignment

open AsymptoticSpectrumDistance

/-- The authors' fraction graph expressed using the bin numbers `Fin 5`. -/
def pentagon : SimpleGraph Letter :=
  (FractionGraphBasic.fractionGraph 5 2).comap (ZMod.finEquiv 5)

/-- A point in bin `a` has a representative `(a + t)/5` with `0 ≤ t < 1`. -/
noncomputable def circlePoint (a : Letter) (t : ℝ) : Circle := ((a.val + t) / 5 : ℝ)

noncomputable abbrev closedPentagon : SimpleGraph Circle :=
  circleGraphClosed (5 / 2) (by norm_num)

def unitScores (score : Word n → Fin n → ℝ) : Prop :=
  ∀ x i, 0 ≤ score x i ∧ score x i < 1

/-- The restriction of the aligned map to the induced domain `D`. -/
noncomputable def alignedMap (D : Finset (Word n)) (score : Word n → Fin n → ℝ)
    (x : ↥(D : Set (Word n))) (i : Fin n) : Circle :=
  circlePoint (x.val i) (score x.val i)

def alignedCohom (D : Finset (Word n)) (score : Word n → Fin n → ℝ) : Prop :=
  IsCohom ((pentagon.strongPower n).induce (D : Set (Word n)))
    (closedPentagon.strongPower n) (alignedMap D score)

/-- Exact maximal domain size for bin-preserving partial cohomomorphisms to the closed circle. -/
def circleMaximum : Prop :=
  (∀ (n : ℕ) (D : Finset (Word n)) (score : Word n → Fin n → ℝ),
    unitScores score → alignedCohom D score → D.card ≤ 4 ^ n) ∧
  (∀ n : ℕ, ∃ (D : Finset (Word n)) (score : Word n → Fin n → ℝ),
    unitScores score ∧ alignedCohom D score ∧ D.card = 4 ^ n)

end SpectralAccumulation.PentagonAlignment
