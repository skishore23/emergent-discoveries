module

public import Publication.Calibration.Embedding
public import Publication.Calibration.CoordinateReindex
public import Publication.Calibration.AdaptiveTranscript

@[expose] public section

open scoped BigOperators
namespace Release

variable {I J : Type} [Fintype I] [Fintype J]

def indexPlant (e : I ≃ J) {d : Vec J} (R : Plant d) : Plant (indexVec e d) :=
  ⟨indexMat e R.val, indexSym e R.property.1, indexPositive e R.property.2.1,
    (indexDiag e R.val).trans (congrArg (indexVec e) R.property.2.2)⟩

theorem indexPlant_injective (e : I ≃ J) (d : Vec J) :
    Function.Injective (indexPlant e (d := d)) := by
  intro R S h
  have hh := congrArg (fun p : Plant (indexVec e d) => indexMat e.symm p.val) h
  exact Subtype.ext (by simpa only [indexPlant,indexMat_inverse] using hh)

theorem reindex_response (e : I ≃ J) {d : Vec J} (R : Plant d) (f : Vec J) :
    plantResponse (indexPlant e R) (indexVec e f) = indexVec e (plantResponse R f) := by
  apply releaseResponse_unique
  change mv (indexMat e R.val) (indexVec e (plantResponse R f)) = indexVec e f
  rw [indexMv]
  exact congrArg (indexVec e) (releaseResponse_measured R.val R.property.2.1 f)

noncomputable def diagonalPlant {I : Type} [Fintype I] (d : Vec I)
    (dp : ∀ i, 0 < d i) : Plant d := by
  classical
  let R : Mat I := fun i j => if i=j then d i else 0
  have action (x : Vec I) (i : I) : mv R x i = d i*x i := by
    unfold mv dot
    simp [R,ite_mul]
  refine ⟨R,?_,?_,?_⟩
  · intro i j
    by_cases h : i=j
    · subst j
      rfl
    · simp [R,h,Ne.symm h]
  · intro x hx
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    have p (j : I) : 0 ≤ x j*(d j*x j) := by nlinarith [mul_nonneg (dp j).le (sq_nonneg (x j))]
    have pos : 0 < x i*(d i*x i) := by nlinarith [mul_pos (dp i) (sq_pos_of_ne_zero hi)]
    unfold dot
    simp only [action]
    exact pos.trans_le (Finset.single_le_sum (fun j _ => p j) (Finset.mem_univ i))
  · funext i
    simp [diag,R]


noncomputable def undoPlant (e : I ≃ J) (d : Vec J) (R : Plant (indexVec e d)) : Plant d :=
  ⟨indexMat e.symm R.val, indexSym e.symm R.property.1, indexPositive e.symm R.property.2.1,
    (indexDiag e.symm R.val).trans ((congrArg (indexVec e.symm) R.property.2.2).trans (indexVec_inverse e d))⟩

theorem undo_injective (e : I ≃ J) (d : Vec J) :
    Function.Injective (undoPlant e d) := by
  intro R S h
  have hh := congrArg (fun p : Plant d => indexMat e p.val) h
  have back (A : Mat I) : indexMat e (indexMat e.symm A) = A := by
    simpa only [Equiv.symm_symm] using indexMat_inverse e.symm A
  exact Subtype.ext (by simpa only [undoPlant,back] using hh)

theorem undo_response (e : I ≃ J) (d : Vec J) (R : Plant (indexVec e d)) (f : Vec I) :
    plantResponse (undoPlant e d R) (indexVec e.symm f) =
      indexVec e.symm (plantResponse R f) := by
  apply releaseResponse_unique
  change mv (indexMat e.symm R.val) (indexVec e.symm (plantResponse R f)) = indexVec e.symm f
  rw [indexMv]
  exact congrArg (indexVec e.symm) (releaseResponse_measured R.val R.property.2.1 f)

private theorem fin_nonzero_reduce (m : ℕ) (d : PosDiagonal (m+1+1)) (first : Vec (Fin (m+1+1)))
    (hz : first ≠ 0) :
    ∃ (e : PosDiagonal (m+1)) (embed : Plant e.val → Plant d.val)
      (query : Vec (Fin (m+1+1)) → Vec (Fin (m+1)))
      (lift : Vec (Fin (m+1+1)) → Vec (Fin (m+1)) → Vec (Fin (m+1+1)))
      (common : Vec (Fin (m+1+1))),
      Function.Injective embed ∧ (∀ R, plantResponse (embed R) first = common) ∧
      (∀ R f, plantResponse (embed R) f = lift f (plantResponse R (query f))) := by
  obtain ⟨i,hi⟩ : ∃ i, first i ≠ 0 := by by_contra! h; exact hz (funext h)
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨E, Ei, _⟩ := indexTwo m i j hj
  have act : indexVec E first none ≠ 0 := by simpa [indexVec,Ei] using hi
  obtain ⟨e,embed,query,lift,common,ep,inj,firstEq,resp⟩ :=
    Coordinates.native_embed (indexVec E d.val) (indexVec E first) (fun k => d.property (E k))
      (.inl act)
  let F := (finSuccEquiv' (0 : Fin (m+1))).symm
  let en : PosDiagonal (m+1) := ⟨indexVec F.symm e,fun k => ep (F.symm k)⟩
  let conv (R : Plant en.val) : Plant e := undoPlant F.symm e R
  let liftPlant (R : Plant en.val) := undoPlant E d.val (embed (conv R))
  refine ⟨en,liftPlant,fun f => indexVec F.symm (query (indexVec E f)),
    fun f z => indexVec E.symm (lift (indexVec E f) (indexVec F z)),
    indexVec E.symm common,?_,?_,?_⟩
  · exact (undo_injective E d.val).comp (inj.comp (undo_injective F.symm e))
  · intro R
    change plantResponse (undoPlant E d.val (embed (conv R))) first = _
    rw [← indexVec_inverse E first,undo_response,firstEq]
  · intro R f
    have h := undo_response E d.val (embed (conv R)) (indexVec E f)
    rw [indexVec_inverse,resp] at h
    rw [h]
    have h2 := undo_response F.symm e R (indexVec F.symm (query (indexVec E f)))
    rw [indexVec_inverse] at h2
    change indexVec E.symm (lift (indexVec E f) (plantResponse (conv R) (query (indexVec E f)))) =
      indexVec E.symm (lift (indexVec E f)
        (indexVec F (plantResponse R (indexVec F.symm (query (indexVec E f))))))
    unfold conv
    rw [h2,Equiv.symm_symm]

private theorem base_two (m : ℕ) (d : PosDiagonal (m+1+1)) :
    ∃ R S : Plant d.val, R ≠ S := by
  let E := (finSuccEquiv' (0 : Fin (m+1+1))).symm
  let E' := (finSuccEquiv' (0 : Fin (m+1))).symm
  let ek : Coordinates.Native m ≃ Fin (m+1+1) :=
    (Equiv.optionCongr E').trans E
  let dn := indexVec ek d.val
  let f : Vec (Coordinates.Native m) := Coordinates.join 1 0
  have active : f none ≠ 0 ∨ f (some none) ≠ 0 := Or.inl one_ne_zero
  obtain ⟨R,x,y,_,hy,h⟩ := Coordinates.first_native_reply dn f
    (fun i => d.property (ek i)) active
  let R' : Plant dn := ⟨R,h.1,h.2.1,h.2.2.1⟩
  let D := diagonalPlant dn (fun i => d.property (ek i))
  refine ⟨undoPlant ek d.val R',undoPlant ek d.val D,fun eq => ?_⟩
  have same := undo_injective ek d.val eq
  have hmat : R = D.val := congrArg Subtype.val same
  have axis := congrFun h.2.2.2 (some none)
  rw [hmat] at axis
  have prod : dn (some none) * y = 0 := by
    simpa [D,f,diagonalPlant,mv,dot,ite_mul,eq_comm,Coordinates.join,Coordinates.pref] using axis
  exact hy ((mul_eq_zero.mp prod).resolve_left (d.property (ek (some none))).ne')

theorem base_fin (n : ℕ) (d : PosDiagonal n) (hn : 2 ≤ n) :
    ∃ R S : Plant d.val, R ≠ S := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => exact base_two m d

theorem reduce_fin (n : ℕ) (d : PosDiagonal (n+1)) (first : Vec (Fin (n+1))) :
    ∃ (e : PosDiagonal n) (embed : Plant e.val → Plant d.val)
      (query : Vec (Fin (n+1)) → Vec (Fin n))
      (lift : Vec (Fin (n+1)) → Vec (Fin n) → Vec (Fin (n+1))) (common : Vec (Fin (n+1))),
      Function.Injective embed ∧ (∀ R, plantResponse (embed R) first = common) ∧
      (∀ R f, plantResponse (embed R) f = lift f (plantResponse R (query f))) := by
  cases n with
  | zero =>
    let e : PosDiagonal 0 := ⟨0,fun i => Fin.elim0 i⟩
    let R := diagonalPlant d.val d.property
    refine ⟨e,fun _ => R,fun _ => 0,fun f _ => plantResponse R f,
      plantResponse R first,?_,fun _ => rfl,fun _ _ => rfl⟩
    intro P Q _
    exact Subtype.ext (funext fun i => Fin.elim0 i)
  | succ m =>
    by_cases h : first = 0
    · let f : Vec (Fin (m+1+1)) := fun _ => 1
      have nz : f ≠ 0 := fun eq => one_ne_zero (congrFun eq 0)
      obtain ⟨e,embed,query,lift,_,inj,_,resp⟩ := fin_nonzero_reduce m d f nz
      refine ⟨e,embed,query,lift,0,inj,?_,resp⟩
      intro R
      rw [h]
      exact releaseResponse_zero _ _
    · exact fin_nonzero_reduce m d first h

noncomputable def exactFamily : AdaptiveTranscript.Family where
  Dimension := PosDiagonal
  Vector := fun n => Vec (Fin n)
  Plant := fun d => Plant d.val
  response := plantResponse
  base := base_fin
  reduce := reduce_fin

theorem adaptive_released_lower (n k : ℕ) (d : PosDiagonal n)
    (policy : AdaptiveTranscript.Policy (Vec (Fin n)) k) (bound : k+1<n) :
    ∃ R S : Plant d.val, R ≠ S ∧
      policy.answers (plantResponse R) = policy.answers (plantResponse S) :=
  exactFamily.indistinguishable k n d policy bound


end Release
