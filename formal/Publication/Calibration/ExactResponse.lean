module

public import Publication.Calibration.Physics
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Release

variable {ι : Type} [Fintype ι]

/-- A strictly positive resistance provides exactly one complete velocity for
any applied force, including a zero force. -/
theorem response_existsUnique (R : Mat ι) (hR : positive R) (f : Vec ι) :
    ∃! y, mv R y = f := by
  let T := Matrix.mulVecLin (Matrix.of R)
  have native (x : Vec ι) : T x = mv R x := rfl
  have kernel : ∀ x : Vec ι, T x = 0 → x = 0 := by
    intro x hx
    by_contra hnz
    have h := hR x hnz
    rw [← native, hx] at h
    simp [dot] at h
  have injective : Function.Injective T := by
    intro u v h
    exact sub_eq_zero.mp (kernel (u-v) (by rw [map_sub,h,sub_self]))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective injective f
  refine ⟨y, (native y).symm.trans hy, fun z hz => injective ?_⟩
  rw [native, hz, hy]

noncomputable def releaseResponse (R : Mat ι) (hp : positive R) (f : Vec ι) : Vec ι :=
  Classical.choose (response_existsUnique R hp f)

theorem releaseResponse_measured (R : Mat ι) (hp : positive R) (f : Vec ι) :
    mv R (releaseResponse R hp f) = f :=
  (Classical.choose_spec (response_existsUnique R hp f)).1

theorem releaseResponse_unique (R : Mat ι) (hp : positive R) (f y : Vec ι)
    (h : mv R y = f) : releaseResponse R hp f = y :=
  ((Classical.choose_spec (response_existsUnique R hp f)).2 y h).symm

theorem releaseResponse_zero (R : Mat ι) (hp : positive R) : releaseResponse R hp 0 = 0 :=
  releaseResponse_unique R hp 0 0 (by funext i; simp [mv, dot])


end Release
