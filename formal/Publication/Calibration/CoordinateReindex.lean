module

public import Publication.Calibration.Physics
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Release

variable {I J : Type} (e : I ≃ J)

def indexVec (x : Vec J) : Vec I := x ∘ e

def indexMat (R : Mat J) : Mat I := fun i j => R (e i) (e j)

theorem indexVec_inverse (x : Vec J) : indexVec e.symm (indexVec e x) = x := by
  funext i
  simp [indexVec]

theorem indexMat_inverse (R : Mat J) : indexMat e.symm (indexMat e R) = R := by
  funext i j
  simp [indexMat]

theorem indexSym {R : Mat J} (h : sym R) : sym (indexMat e R) := fun i j => h (e i) (e j)

theorem indexDiag (R : Mat J) : diag (indexMat e R) = indexVec e (diag R) := rfl

variable [Fintype I] [Fintype J]

theorem indexDot (x y : Vec J) : dot (indexVec e x) (indexVec e y) = dot x y :=
  Equiv.sum_comp e (fun i => x i * y i)

theorem indexMv (R : Mat J) (x : Vec J) : mv (indexMat e R) (indexVec e x) = indexVec e (mv R x) := by
  funext i
  exact indexDot e (R (e i)) x

theorem indexPositive {R : Mat J} (hR : positive R) : positive (indexMat e R) := by
  intro x xne
  let y := indexVec e.symm x
  have indexed : indexVec e y = x := indexVec_inverse e.symm x
  have yne : y ≠ 0 := by
    intro zero
    rw [zero] at indexed
    exact xne indexed.symm
  rw [← indexed, indexMv, indexDot]
  exact hR y yne

/-- A chosen ordered active pair occupies the first two slots; the remaining
axes retain a bijective finite indexing. No original coordinate is merged. -/
theorem indexTwo (m : ℕ) (i j : Fin (m+1+1)) (distinct : j ≠ i) :
    ∃ e : Option (Option (Fin m)) ≃ Fin (m+1+1), e none = i ∧ e (some none) = j := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq distinct
  let e := (finSuccEquiv' i).trans (Equiv.optionCongr (finSuccEquiv' k))
  refine ⟨e.symm, ?_, ?_⟩
  · rfl
  · exact hk


end Release
