import RelabeledInversePentagonSpec
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RelabeledInverse

open Matrix

private theorem unit_det_of_full_rank {F : Type*} [Field F] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) F) (h : A.rank = r) : IsUnit A.det := by
  have hs : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h)
  obtain ⟨f, hf⟩ := A.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  apply Matrix.isUnit_det_of_right_inverse (B := LinearMap.toMatrix' f)
  apply (Matrix.toLin' (R := F)).injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hf

/-- A full-row-rank rectangular matrix has a square minor on all its rows. -/
theorem selectColumns {F J : Type*} [Field F] [Fintype J] {r : ℕ}
    (A : Matrix (Fin r) J F) (h : A.rank = r) :
    ∃ c : Fin r ↪ J, IsUnit (A.submatrix id c).det := by
  classical
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent F (Set.range A.col)
  have hb' (v : b) : ∃ j, A.col j = v.val := hb v.property
  let pick (v : b) : J := Classical.choose (hb' v)
  have hp (v : b) : A.col (pick v) = v.val := Classical.choose_spec (hb' v)
  have he : Function.Injective pick := by
    intro x y hxy
    apply Subtype.ext
    rw [← hp x, ← hp y, hxy]
  let : Fintype b := Fintype.ofInjective pick he
  have hcard : Fintype.card b = r := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi]
    have hrange : Set.range (Subtype.val : b → (Fin r → F)) = b := by
      ext v
      simp
    rw [hrange]
    change Module.finrank F (Submodule.span F b) = r
    rw [hs, ← Matrix.rank_eq_finrank_span_cols, h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let c : Fin r ↪ J := ⟨pick ∘ e, he.comp e.injective⟩
  have hc : (A.submatrix id c).col = Subtype.val ∘ e := by
    funext j i
    exact congrFun (hp (e j)) i
  have hli : LinearIndependent F (A.submatrix id c).col := by
    rw [hc]
    exact hi.comp e e.injective
  refine ⟨c, unit_det_of_full_rank _ ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli).symm

/-- Restricting an invertible matrix to any chosen rows gives full row rank. -/
theorem rank_restrictRows {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (h : IsUnit A.det) (e : Fin r ↪ Fin k) :
    (A.submatrix e id).rank = r := by
  suffices hs : Function.Surjective (A.submatrix e id).mulVec by
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hs
  intro y
  classical
  let z : Fin k → F := fun i => if hi : i ∈ Set.range e then
    y (Classical.choose hi) else 0
  have hz (i : Fin r) : z (e i) = y i := by
    have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    rw [show z (e i) = _ from dite_eq_left hi]
    exact congrArg y (e.injective (Classical.choose_spec hi))
  have hs : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr h))
  obtain ⟨x, hx⟩ := hs z
  refine ⟨x, funext fun i => ?_⟩
  exact (congrFun hx (e i)).trans (hz i)

/-- Restricting to any chosen columns permits selecting equally many pivot rows. -/
theorem selectRows {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (h : IsUnit A.det) (e : Fin r ↪ Fin k) :
    ∃ d : Fin r ↪ Fin k, IsUnit (A.submatrix d e).det := by
  obtain ⟨d, hd⟩ := selectColumns (Aᵀ.submatrix e id)
    (rank_restrictRows Aᵀ (by simpa using h) e)
  refine ⟨d, ?_⟩
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
  exact hd

/-- The first stage uses only the reference blocks and the first matched. -/
theorem firstStage {F : Type*} [Field F] {k x : ℕ}
    (L R : Matrix (Fin k) (Fin k) F)
    (hL : IsUnit L.det) (hR : IsUnit R.det) (matched : Fin x ↪ Fin k) :
    ∃ (rows pivots : Fin x ↪ Fin k),
      IsUnit (L.submatrix rows matched).det ∧ IsUnit (R.submatrix rows pivots).det := by
  obtain ⟨rows, hr⟩ := selectRows L hL matched
  obtain ⟨pivots, hp⟩ := selectColumns (R.submatrix rows id) (rank_restrictRows R hR rows)
  exact ⟨rows, pivots, hr, hp⟩

/-- The second stage keeps exactly the matching second columns and
    re-pivots the first block inside the first group of matched. -/
theorem secondStage {F : Type*} [Field F] {x r : ℕ}
    (L R : Matrix (Fin x) (Fin x) F)
    (hL : IsUnit L.det) (hR : IsUnit R.det) (matched : Fin r ↪ Fin x) :
    ∃ (rows left : Fin r ↪ Fin x),
      IsUnit (L.submatrix rows left).det ∧ IsUnit (R.submatrix rows matched).det := by
  obtain ⟨rows, hr⟩ := selectRows R hR matched
  obtain ⟨left, hl⟩ := selectColumns (L.submatrix rows id) (rank_restrictRows L hL rows)
  exact ⟨rows, left, hl, hr⟩

open ArbitraryAffine (Word)

end RelabeledInverse
