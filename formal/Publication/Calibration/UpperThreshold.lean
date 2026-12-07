module

public import Publication.Calibration.ExactResponse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

open scoped Matrix

namespace Release

variable {I J : Type} [Fintype I] [Fintype J]

/-- The original clamp and enough independent complete velocities uniquely
identify the resistance. The forces need not be prescribed velocities. -/
theorem unique_from_independent_velocities (R S : Mat I) (sr : sym R) (ss : sym S)
    (diag_eq : diag R = diag S) (y : J → Vec I) (ind : LinearIndependent ℝ y)
    (count : Fintype.card I ≤ Fintype.card J + 1) (eqs : ∀ j, mv R (y j) = mv S (y j)) : R = S := by
  classical
  let H : Matrix I I ℝ := Matrix.of R - Matrix.of S
  let T := Matrix.mulVecLin H
  have hd (i : I) : H i i = 0 := sub_eq_zero.mpr (congrFun diag_eq i)
  have hs (i j : I) : H i j = H j i := by change R i j - S i j = _; rw [sr i j, ss i j]; rfl
  have annihilates (j : J) : T (y j) = 0 := by
    change (Matrix.of R - Matrix.of S) *ᵥ (y j) = 0
    rw [Matrix.sub_mulVec]
    exact sub_eq_zero.mpr (eqs j)
  have sub : Submodule.span ℝ (Set.range y) ≤ LinearMap.ker T :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact annihilates j)
  have dimension : Fintype.card J ≤ Module.finrank ℝ (LinearMap.ker T) := by
    rw [← finrank_span_eq_card ind]
    exact Submodule.finrank_mono sub
  have rank : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) =
      Fintype.card I := T.finrank_range_add_finrank_ker.trans (Module.finrank_fintype_fun_eq_card _)
  have bound : Module.finrank ℝ (LinearMap.range T) ≤ 1 := by
    apply Nat.le_of_add_le_add_right (b := Module.finrank ℝ (LinearMap.ker T))
    exact rank.le.trans (count.trans (by simpa only [Nat.add_comm] using Nat.add_le_add_right dimension 1))
  funext i j
  apply sub_eq_zero.mp
  change H i j = 0
  by_contra nonzero
  have nonzero' : H j i ≠ 0 := hs i j ▸ nonzero
  let col (k : I) : LinearMap.range T := ⟨T (Pi.single k 1), ⟨Pi.single k 1,rfl⟩⟩
  have entry (k l : I) : (col k : Vec I) l = H l k := by
    change (H *ᵥ Pi.single k 1) l = _
    rw [Matrix.mulVec_single_one]
    rfl
  have two : LinearIndependent ℝ ![col i,col j] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have hi := congrArg (fun v : LinearMap.range T => (v : Vec I) i) h
    have hj := congrArg (fun v : LinearMap.range T => (v : Vec I) j) h
    change a * (col i : Vec I) i + b * (col j : Vec I) i = 0 at hi
    change a * (col i : Vec I) j + b * (col j : Vec I) j = 0 at hj
    rw [entry,entry,hd, mul_zero,zero_add] at hi
    rw [entry,entry,hd, mul_zero,add_zero] at hj
    exact ⟨(mul_eq_zero.mp hj).resolve_right nonzero', (mul_eq_zero.mp hi).resolve_right nonzero⟩
  have enough := two.fintype_card_le_finrank
  simp only [Fintype.card_fin] at enough
  omega

/-- Any n−1 independent released force calls recover a positive symmetric
resistance with known clamp diagonal. -/
theorem unique_from_independent_forces (R S : Mat I) (pr : positive R) (ps : positive S)
    (sr : sym R) (ss : sym S) (diag_eq : diag R = diag S) (f : J → Vec I)
    (ind : LinearIndependent ℝ f) (count : Fintype.card I ≤ Fintype.card J + 1)
    (eqs : ∀ j, releaseResponse R pr (f j) = releaseResponse S ps (f j)) : R = S := by
  let y j := releaseResponse R pr (f j)
  let A := Matrix.mulVecLin (Matrix.of R)
  have applied : A ∘ y = f := funext (fun j => releaseResponse_measured R pr (f j))
  have yi : LinearIndependent ℝ y := LinearIndependent.of_comp A (applied.symm ▸ ind)
  apply unique_from_independent_velocities R S sr ss diag_eq y yi count
  intro j
  have lhs := releaseResponse_measured R pr (f j)
  have rhs := releaseResponse_measured S ps (f j)
  rw [← eqs j] at rhs
  exact lhs.trans rhs.symm


end Release
