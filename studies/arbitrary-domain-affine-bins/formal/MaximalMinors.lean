import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace ArbitraryAffineMatrix

variable {F : Type*} [Field F]
variable {I J : Type*} {k : ℕ}

structure MinorPair (T : Matrix I J F) (k : ℕ) where
  rows : Fin k ↪ I
  left : Fin k ↪ J
  right : Fin k ↪ J
  disjoint : ∀ a b, left a ≠ right b
  left_unit : IsUnit (T.submatrix rows left).det
  right_unit : IsUnit (T.submatrix rows right).det

noncomputable def minorEquiv (T : Matrix I J F) (r : Fin k ↪ I) (c : Fin k ↪ J)
    (h : IsUnit (T.submatrix r c).det) : (Fin k → F) ≃ₗ[F] (Fin k → F) :=
  (T.submatrix r c).toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ h)

@[simp] theorem minorEquiv_apply (T : Matrix I J F) (r : Fin k ↪ I) (c : Fin k ↪ J)
    (h : IsUnit (T.submatrix r c).det) (x : Fin k → F) :
    minorEquiv T r c h x = (T.submatrix r c) *ᵥ x := rfl

private noncomputable def rowBlock (T : Matrix I J F) (c : Fin k ↪ J) (i : I) :
    Matrix (Fin 1) (Fin k) F := fun _ b => T i (c b)

private def colBlock (T : Matrix I J F) (r : Fin k ↪ I) (j : J) :
    Matrix (Fin k) (Fin 1) F := fun a _ => T (r a) j

noncomputable def coeff (T : Matrix I J F) (r : Fin k ↪ I) (c : Fin k ↪ J) (i : I) :
    Fin k → F := fun a => (rowBlock T c i * (T.submatrix r c)⁻¹) 0 a

noncomputable def residual (T : Matrix I J F) (r : Fin k ↪ I) (c : Fin k ↪ J)
    (i : I) (j : J) : F :=
  T i j - ∑ a, coeff T r c i a * T (r a) j

theorem pivot_extension (T : Matrix I J F) (r : Fin k ↪ I) (c : Fin k ↪ J)
    (h : IsUnit (T.submatrix r c).det) (i : I) (j : J)
    (hi : i ∉ Set.range r) (hj : j ∉ Set.range c)
    (hp : residual T r c i j ≠ 0) :
    IsUnit (T.submatrix (Fin.Embedding.snoc r hi) (Fin.Embedding.snoc c hj)).det := by
  let A := T.submatrix r c
  let B := colBlock T r j
  let C := rowBlock T c i
  let D : Matrix (Fin 1) (Fin 1) F := fun _ _ => T i j
  let : Invertible A := Matrix.invertibleOfIsUnitDet A h
  let e : Fin k ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv
  have he (a : Fin k) : e (.inl a) = a.castSucc := by ext; simp [e]
  have he' (a : Fin 1) : e (.inr a) = Fin.last k := by
    have : a = 0 := Subsingleton.elim _ _
    subst a
    ext
    simp [e]
  have hblock : (T.submatrix (Fin.Embedding.snoc r hi) (Fin.Embedding.snoc c hj)).submatrix e e =
      fromBlocks A B C D := by
    ext (a | a) (b | b) <;>
      simp only [Matrix.submatrix_apply, he, he', Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last] <;> rfl
  rw [← det_submatrix_equiv_self e, hblock, det_fromBlocks₁₁]
  apply h.mul
  rw [isUnit_iff_ne_zero]
  rw [det_fin_one, Matrix.sub_apply, invOf_eq_nonsing_inv]
  exact hp


theorem exists_maximal [Fintype I] (T : Matrix I J F) :
    ∃ k, Nonempty (MinorPair T k) ∧ ∀ j, Nonempty (MinorPair T j) → j ≤ k := by
  classical
  let good : ℕ → Prop := fun j => Nonempty (MinorPair T j)
  let _ : DecidablePred good := Classical.decPred _
  let k := Nat.findGreatest good (Fintype.card I)
  have empty : good 0 := by
    let ri : Fin 0 ↪ I := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
    let ci : Fin 0 ↪ J := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
    exact ⟨⟨ri, ci, ci, fun x => Fin.elim0 x, by simp, by simp⟩⟩
  refine ⟨k, Nat.findGreatest_spec (Nat.zero_le _) empty, ?_⟩
  intro j hj
  obtain ⟨P⟩ := hj
  have hcard : j ≤ Fintype.card I := by
    simpa using Fintype.card_le_of_injective P.rows P.rows.injective
  exact Nat.le_findGreatest hcard ⟨P⟩

def MinorPair.Outside {T : Matrix I J F} (P : MinorPair T k) (j : J) : Prop :=
  j ∉ Set.range P.left ∧ j ∉ Set.range P.right

theorem residual_choice {T : Matrix I J F} (P : MinorPair T k)
    (hmax : ¬ Nonempty (MinorPair T (k+1))) (i : I) (hi : i ∉ Set.range P.rows) :
    ∃ c : Fin k ↪ J, (c = P.left ∨ c = P.right) ∧
      ∀ u v, P.Outside u → P.Outside v →
        residual T P.rows c i u ≠ 0 → residual T P.rows c i v ≠ 0 → u = v := by
  classical
  have same (u v : J) (hu : P.Outside u) (hv : P.Outside v)
      (h₁ : residual T P.rows P.left i u ≠ 0) (h₂ : residual T P.rows P.right i v ≠ 0) :
      u = v := by
    by_contra huv
    apply hmax
    refine ⟨⟨Fin.Embedding.snoc P.rows hi, Fin.Embedding.snoc P.left hu.1,
      Fin.Embedding.snoc P.right hv.2, ?_, pivot_extension T _ _ P.left_unit _ _ hi hu.1 h₁,
      pivot_extension T _ _ P.right_unit _ _ hi hv.2 h₂⟩⟩
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · simpa using huv
      · simpa using fun h => hu.2 ⟨b,h.symm⟩
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · simpa using fun h => hv.1 ⟨a,h⟩
      · simpa using P.disjoint a b
  by_cases h : ∃ v, P.Outside v ∧ residual T P.rows P.right i v ≠ 0
  · obtain ⟨v,hv,hv'⟩ := h
    exact ⟨P.left, Or.inl rfl, fun u w hu hw hu' hw' =>
      (same u v hu hv hu' hv').trans (same w v hw hv hw' hv').symm⟩
  · exact ⟨P.right, Or.inr rfl, fun u _ hu _ hu' _ => (h ⟨u,hu,hu'⟩).elim⟩


/-- The two selected column lists, with their original positions distinguished. -/
def MinorPair.columns {T : Matrix I J F} (P : MinorPair T k) : Fin k ⊕ Fin k ↪ J where
  toFun := Sum.elim P.left P.right
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (P.left.injective h)
      | inr b => exact (P.disjoint a b h).elim
    | inr a =>
      cases b with
      | inl b => exact (P.disjoint b a h.symm).elim
      | inr b => exact congrArg Sum.inr (P.right.injective h)

theorem MinorPair.outside_iff {T : Matrix I J F} (P : MinorPair T k) (j : J) :
    P.Outside j ↔ j ∉ Set.range P.columns := by
  constructor
  · rintro ⟨hl,hr⟩ ⟨a,ha⟩
    cases a with
    | inl a => exact hl ⟨a,ha⟩
    | inr a => exact hr ⟨a,ha⟩
  · intro h
    exact ⟨fun ⟨a,ha⟩ => h ⟨Sum.inl a,ha⟩, fun ⟨a,ha⟩ => h ⟨Sum.inr a,ha⟩⟩

/-- Subtract selected rows so each remaining row has at most one nonzero outside
the selected columns. The correction is factored through exactly `3*k` positions. -/
theorem decompose [Fintype J] {T : Matrix I J F} (P : MinorPair T k)
    (hmax : ¬ Nonempty (MinorPair T (k+1))) :
    ∃ S Q : Matrix I J F, T = S + Q ∧
      (∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v) ∧ Q.rank ≤ 3*k := by
  classical
  have localRows (i : I) :
      ∃ w : Fin k → F, ∀ u v, P.Outside u → P.Outside v →
        T i u - ∑ a, w a * T (P.rows a) u ≠ 0 →
        T i v - ∑ a, w a * T (P.rows a) v ≠ 0 → u = v := by
    by_cases hi : i ∈ Set.range P.rows
    · obtain ⟨a, rfl⟩ := hi
      refine ⟨fun b => if b = a then 1 else 0, ?_⟩
      intro u v hu hv hn _
      exfalso
      apply hn
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · obtain ⟨c, _, hc⟩ := residual_choice P hmax i hi
      exact ⟨coeff T P.rows c i, hc⟩
  choose w hw using localRows
  let R : Matrix I J F := fun i j => T i j - ∑ a, w i a * T (P.rows a) j
  let S : Matrix I J F := fun i j => if P.Outside j then R i j else 0
  let U : Matrix I (Fin k ⊕ (Fin k ⊕ Fin k)) F :=
    fun i => Sum.elim (w i) (fun b => R i (P.columns b))
  let V : Matrix (Fin k ⊕ (Fin k ⊕ Fin k)) J F :=
    fun a j => Sum.elim (fun b => T (P.rows b) j)
      (fun b => if P.columns b = j then 1 else 0) a
  refine ⟨S, U * V, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    change T i j = S i j + ((∑ a, w i a * T (P.rows a) j) +
      ∑ b : Fin k ⊕ Fin k, R i (P.columns b) * (if P.columns b = j then 1 else 0))
    by_cases hj : P.Outside j
    · have hh (b : Fin k ⊕ Fin k) : P.columns b ≠ j :=
        fun h => (P.outside_iff j).mp hj ⟨b,h⟩
      simp [S, hj, R, hh]
    · have hin : j ∈ Set.range P.columns := by
        by_contra h
        exact hj ((P.outside_iff j).mpr h)
      obtain ⟨b,rfl⟩ := hin
      rw [Finset.sum_eq_single b]
      · simp [S, hj, R]
      · intro a _ ha
        simp [ha]
      · simp
  · intro i u v hu hv
    by_cases h₁ : P.Outside u
    · by_cases h₂ : P.Outside v
      · exact hw i u v h₁ h₂ (by simpa [S,h₁,R] using hu) (by simpa [S,h₂,R] using hv)
      · simp [S,h₂] at hv
    · simp [S,h₁] at hu
  · exact (rank_mul_le_left U V).trans (by
      simpa [Fintype.card_sum, Nat.mul_succ, Nat.add_assoc, Nat.mul_comm] using U.rank_le_card_width)

theorem maximal_decomposition [Fintype I] [Fintype J] (T : Matrix I J F) :
    ∃ (k : ℕ) (_ : MinorPair T k) (S Q : Matrix I J F),
      T = S + Q ∧ (∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v) ∧ Q.rank ≤ 3*k := by
  obtain ⟨k, ⟨P⟩, h⟩ := exists_maximal T
  obtain ⟨S,Q,hS,hrows,hQ⟩ := decompose P (fun hP => by have := h _ hP; omega)
  exact ⟨k,P,S,Q,hS,hrows,hQ⟩


/-- The nonzero columns of a one-sparse-row matrix give a matching, with
one original row chosen per used column. -/
theorem sparse_matching [Fintype I] [Fintype J] (S : Matrix I J F)
    (hs : ∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v) :
    ∃ (h : ℕ) (r : Fin h ↪ I) (c : Fin h ↪ J),
      S.rank ≤ h ∧ ∀ a, S (r a) (c a) ≠ 0 := by
  classical
  let C := Finset.univ.filter (fun j => ∃ i, S i j ≠ 0)
  let e : Fin C.card ≃ {j // j ∈ C} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let c : Fin C.card ↪ J := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hc (a : Fin C.card) : ∃ i, S i (c a) ≠ 0 :=
    (Finset.mem_filter.mp (e a).property).2
  choose r hr using hc
  have hinj : Function.Injective r := by
    intro a b hab
    apply c.injective
    exact hs (r a) _ _ (hr a) (hab.symm ▸ hr b)
  refine ⟨C.card, ⟨r, hinj⟩, c, ?_, hr⟩
  rw [← rank_transpose]
  apply rank_le_card_of_support_subset
  intro j hj
  change j ∈ C
  by_contra hn
  apply hj
  funext i
  change S i j = 0
  by_contra hi
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i,hi⟩⟩)

theorem rank_add_bound [Fintype I] [Fintype J] (S Q : Matrix I J F) :
    (S+Q).rank ≤ S.rank + Q.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h := Submodule.finrank_sup_add_finrank_inf_eq S.mulVecLin.range Q.mulVecLin.range
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (by omega)

/-- At a matched row, evaluation uses only its selected nonzero column. -/
theorem matched_apply [Fintype J] (S : Matrix I J F)
    (hs : ∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v)
    (i : I) (j : J) (hj : S i j ≠ 0) (x : J → F) :
    (S *ᵥ x) i = S i j * x j := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · intro a _ ha
    have hz : S i a = 0 := not_ne_iff.mp (fun hn => ha (hs i a j hn hj))
    simp [hz]
  · simp

/-- One interface for a square invertible inverse-bin matrix. -/
theorem invertible_dichotomy {n : ℕ} (T : Matrix (Fin n) (Fin n) F) (hT : IsUnit T.det) :
    ∃ (k : ℕ) (_ : MinorPair T k) (S Q : Matrix (Fin n) (Fin n) F)
      (h : ℕ) (r : Fin h ↪ Fin n) (c : Fin h ↪ Fin n),
      T = S+Q ∧
      (∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v) ∧
      Q.rank ≤ 3*k ∧ n ≤ h + Q.rank ∧ ∀ a, S (r a) (c a) ≠ 0 := by
  obtain ⟨k,P,S,Q,hT',hs,hQ⟩ := maximal_decomposition T
  obtain ⟨h,r,c,hh,hm⟩ := sparse_matching S hs
  refine ⟨k,P,S,Q,h,r,c,hT',hs,hQ,?_ ,hm⟩
  have hfull : T.rank = n := by
    simpa using rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hT)
  calc
    n = T.rank := hfull.symm
    _ = (S+Q).rank := congrArg Matrix.rank hT'
    _ ≤ h + Q.rank := (rank_add_bound S Q).trans (Nat.add_le_add_right hh _)

end ArbitraryAffineMatrix
