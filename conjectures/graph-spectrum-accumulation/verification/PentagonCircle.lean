import PentagonAlignment
import PentagonCircleSpec

namespace SpectralAccumulation.PentagonAlignment

open AsymptoticSpectrumDistance

private theorem normDistinction (d : ℝ) (lower : -1 < d) (upper : d < 1) :
    2 / 5 < ‖(d : Circle)‖ ↔
      (-(3 / 5) < d ∧ d < -(2 / 5)) ∨ (2 / 5 < d ∧ d < 3 / 5) := by
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  rw [abs_sub_round_eq_min, lt_min_iff]
  by_cases sign : 0 ≤ d
  · rw [Int.fract_eq_self.mpr ⟨sign, upper⟩]
    constructor
    · intro h
      exact Or.inr ⟨h.1, by linarith [h.2]⟩
    · rintro (⟨lo, hi⟩ | ⟨lo, hi⟩)
      · linarith
      · exact ⟨lo, by linarith⟩
  · have fract : Int.fract d = d + 1 := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, -1, ?_⟩
      norm_num
    rw [fract]
    constructor
    · intro h
      exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · rintro (⟨lo, hi⟩ | ⟨lo, hi⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith

/-- With fixed pentagon bins, strict separation is precisely the directed residual inequality. -/
theorem circleDistinction (a b : Letter) {u v : ℝ} (hu : 0 ≤ u ∧ u < 1)
    (hv : 0 ≤ v ∧ v < 1) :
    2 / 5 < circleDistance (circlePoint a u) (circlePoint b v) ↔
      orderedDistinction a b u v := by
  let d : ℝ := (a.val + u) / 5 - (b.val + v) / 5
  have aNonneg : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have bNonneg : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have aBound : (a.val : ℝ) ≤ 4 := by exact_mod_cast (show a.val ≤ 4 by omega)
  have bBound : (b.val : ℝ) ≤ 4 := by exact_mod_cast (show b.val ≤ 4 by omega)
  have lower : -1 < d := by dsimp [d]; linarith [hu.1, hv.2]
  have upper : d < 1 := by dsimp [d]; linarith [hu.2, hv.1]
  unfold circleDistance circlePoint
  rw [dist_eq_norm, ← AddCircle.coe_sub, normDistinction d lower upper]
  clear lower upper aNonneg bNonneg aBound bBound
  dsimp [d]
  rcases hu with ⟨uNonneg, uSmall⟩
  rcases hv with ⟨vNonneg, vSmall⟩
  have step (a b : Letter) : b = a + 2 ↔ b.val = (a.val + 2) % 5 := Fin.val_inj.symm
  rw [orderedDistinction, step, step]
  fin_cases a <;> fin_cases b <;>
    norm_num only [id_eq, Fin.val_mk, false_and, true_and, false_or, or_false] <;>
    (constructor
     · rintro (⟨lo, hi⟩ | ⟨lo, hi⟩) <;> linarith
     · intro h
       first | contradiction | (left; constructor <;> linarith) | (right; constructor <;> linarith))

private theorem pentagonDistinction (a b : Letter) :
    (a ≠ b ∧ ¬pentagon.Adj a b) ↔ (b = a + 2 ∨ a = b + 2) := by
  change (a ≠ b ∧ ¬(ZMod.finEquiv 5 a ≠ ZMod.finEquiv 5 b ∧
    FractionGraphBasic.distMod 5 (ZMod.finEquiv 5 a) (ZMod.finEquiv 5 b) < 2)) ↔ _
  fin_cases a <;> fin_cases b <;> decide

private theorem powerDistinction {V : Type*} (G : SimpleGraph V) (x y : Fin n → V) :
    (x ≠ y ∧ ¬(G.strongPower n).Adj x y) ↔
      ∃ i, x i ≠ y i ∧ ¬G.Adj (x i) (y i) := by
  classical
  constructor
  · rintro ⟨ne, notAdj⟩
    by_contra! all
    exact notAdj ⟨ne, fun i => or_iff_not_imp_left.mpr (all i)⟩
  · rintro ⟨i, ne, notAdj⟩
    exact ⟨fun eq => ne (congrFun eq i), fun adj => (adj.2 i).elim ne notAdj⟩

private theorem closedDistinction (u v : Circle) :
    (u ≠ v ∧ ¬closedPentagon.Adj u v) ↔ 2 / 5 < circleDistance u v := by
  change (u ≠ v ∧ ¬(u ≠ v ∧ circleDistance u v ≤ 1 / (5 / 2))) ↔ _
  have radius : (1 : ℝ) / (5 / 2) = 2 / 5 := by norm_num
  rw [radius]
  constructor
  · rintro ⟨hne, notAdj⟩
    exact lt_of_not_ge fun le => notAdj ⟨hne, le⟩
  · intro sep
    refine ⟨?_, fun adj => (not_le_of_gt sep) adj.2⟩
    intro eq
    subst v
    unfold circleDistance at sep
    rw [dist_self] at sep
    norm_num at sep

/-- The finite residual predicate is equivalent to the native graph cohomomorphism condition. -/
theorem alignedCohom_iff (D : Finset (Word n)) (score : Word n → Fin n → ℝ)
    (unit : unitScores score) : alignedCohom D score ↔ preserves D score := by
  constructor
  · intro cohom x hx y hy
    rintro ⟨i, sep⟩
    let xD : ↥(D : Set (Word n)) := ⟨x, hx⟩
    let yD : ↥(D : Set (Word n)) := ⟨y, hy⟩
    have source := (powerDistinction pentagon x y).mpr ⟨i, (pentagonDistinction _ _).mpr sep⟩
    obtain ⟨j, target⟩ := (powerDistinction closedPentagon (alignedMap D score xD)
      (alignedMap D score yD)).mp (cohom xD yD (fun eq => source.1 (congrArg Subtype.val eq)) source.2)
    exact ⟨j, (circleDistinction _ _ (unit x j) (unit y j)).mp ((closedDistinction _ _).mp target)⟩
  · intro preserved x y ne notAdj
    obtain ⟨i, source⟩ := (powerDistinction pentagon x.val y.val).mp
      ⟨fun eq => ne (Subtype.ext eq), notAdj⟩
    obtain ⟨j, target⟩ := preserved x.val x.property y.val y.property
      ⟨i, (pentagonDistinction _ _).mp source⟩
    apply (powerDistinction closedPentagon _ _).mpr
    exact ⟨j, (closedDistinction _ _).mpr ((circleDistinction _ _ (unit x.val j) (unit y.val j)).mpr target)⟩

/-- Exact block maximum for aligned cohomomorphisms in the authors' circle graph. -/
theorem alignedCircleMaximum : circleMaximum := by
  constructor
  · intro n D score unit cohom
    exact alignedPentagonBound n D score ((alignedCohom_iff D score unit).mp cohom)
  · intro n
    obtain ⟨D, score, preserved, card, unit⟩ := alignedPentagonAttainsWithUnitScores n
    exact ⟨D, score, unit, (alignedCohom_iff D score unit).mpr preserved, card⟩

end SpectralAccumulation.PentagonAlignment

#print SpectralAccumulation.PentagonAlignment.alignedCohom
#print SpectralAccumulation.PentagonAlignment.circlePoint
#print SpectralAccumulation.PentagonAlignment.circleMaximum
#check SpectralAccumulation.PentagonAlignment.alignedCircleMaximum
#print axioms SpectralAccumulation.PentagonAlignment.alignedCircleMaximum
