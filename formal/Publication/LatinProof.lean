import Publication.LatinSpec
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LatinSpec

set_option linter.unusedSimpArgs false

private theorem exists_away_from_two {n : Nat} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ x : Fin n, x ≠ a ∧ x ≠ b := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  have hxy : x ≠ y := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hxz : x ≠ z := fun h => Nat.noConfusion (congrArg Fin.val h)
  have hyz : y ≠ z := by
    intro h
    have bad : 1 = 2 := congrArg Fin.val h
    omega
  by_cases hx : x = a
  · by_cases hy : y = b
    · exact ⟨z, by simpa [← hx] using Ne.symm hxz, by simpa [← hy] using Ne.symm hyz⟩
    · exact ⟨y, by simpa [← hx] using Ne.symm hxy, hy⟩
  · by_cases hb : x = b
    · by_cases hy : y = a
      · exact ⟨z, by simpa [← hy] using Ne.symm hyz, by simpa [← hb] using Ne.symm hxz⟩
      · exact ⟨y, hy, by simpa [← hb] using Ne.symm hxy⟩
    · exact ⟨x, hx, hb⟩

private def sevenQueries {n : Nat} (e a : Fin n) : Fin 7 → Query n :=
  ![⟨some e, some e, some e⟩, ⟨some e, some e, none⟩,
    ⟨some e, some a, some a⟩, ⟨some e, none, some e⟩,
    ⟨some a, some e, some a⟩, ⟨none, some e, some e⟩,
    ⟨some a, some a, none⟩]

private def sevenRecords {n : Nat} (e a b inv y : Fin n) : Fin 7 → Cell n :=
  ![(a, y), (a, inv), (b, e), (a, e), (e, b), (e, a), (e, e)]

theorem attainable_seven_of_identity {n : Nat} (hn : 3 ≤ n) (L : Square n)
    (e : Fin n) (leftId : ∀ x, L.entry e x = x) (rightId : ∀ x, L.entry x e = x) :
    Attainable L 7 := by
  obtain ⟨a, hae, _⟩ := exists_away_from_two hn e e
  obtain ⟨b, hbe, hba⟩ := exists_away_from_two hn e a
  obtain ⟨inv, hinv⟩ := (L.rowBijective a).2 e
  have hie : inv ≠ e := by
    intro h
    exact hae ((rightId a).symm.trans (h ▸ hinv))
  obtain ⟨y, hye, hyi⟩ := exists_away_from_two hn e inv
  have hyval : L.entry a y ≠ e := fun h =>
    hyi ((L.rowBijective a).1 (h.trans hinv.symm))
  refine ⟨sevenQueries e a, sevenRecords e a b inv y, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [sevenQueries, sevenRecords, accepts, leftId, rightId,
      hinv, hae, hbe, hba, hie, hye, hyval, Ne.symm hae, Ne.symm hbe, Ne.symm hba,
      Ne.symm hie, Ne.symm hye, Ne.symm hyval]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      first | omega | simp [sevenQueries, sevenRecords, accepts, leftId, rightId, hinv]

private def reindex {n : Nat} (L : Square n) (r c : Fin n ≃ Fin n) : Square n where
  entry x y := L.entry (r x) (c y)
  rowBijective x := ⟨fun {_ _} h => c.injective ((L.rowBijective (r x)).1 h),
    fun y => by
      obtain ⟨z, hz⟩ := (L.rowBijective (r x)).2 y
      exact ⟨c.symm z, by simpa using hz⟩⟩
  colBijective y := ⟨fun {_ _} h => r.injective ((L.colBijective (c y)).1 h),
    fun x => by
      obtain ⟨z, hz⟩ := (L.colBijective (c y)).2 x
      exact ⟨r.symm z, by simpa using hz⟩⟩

private theorem attainable_reindex {n k : Nat} (L : Square n) (r c : Fin n ≃ Fin n)
    (h : Attainable (reindex L r c) k) : Attainable L k := by
  obtain ⟨menu, records, own, prior⟩ := h
  let q (i : Fin k) : Query n :=
    ⟨(menu i).row.map r, (menu i).col.map c, (menu i).symbol⟩
  let w (i : Fin k) : Cell n := (r (records i).1, c (records i).2)
  have map_iff (f : Fin n ≃ Fin n) (o : Option (Fin n)) (x : Fin n) :
      o.map f = some (f x) ↔ o = some x := by
    cases o <;> simp [f.injective.eq_iff]
  have accept_iff (i j : Fin k) :
      accepts L (q i) (w j) ↔ accepts (reindex L r c) (menu i) (records j) := by
    simp [accepts, q, w, reindex, map_iff]
  exact ⟨q, w, fun i => (accept_iff i i).mpr (own i),
    fun i j hij h => prior i j hij ((accept_iff i j).mp h)⟩

theorem attainable_seven {n : Nat} (hn : 3 ≤ n) (L : Square n) : Attainable L 7 := by
  let o : Fin n := ⟨0, by omega⟩
  let e := L.entry o o
  let row := Equiv.ofBijective _ (L.colBijective o)
  let col := Equiv.ofBijective _ (L.rowBijective o)
  have hr : row.symm e = o := row.symm_apply_apply o
  have hc : col.symm e = o := col.symm_apply_apply o
  apply attainable_reindex L row.symm col.symm
  apply attainable_seven_of_identity hn _ e
  · intro x
    change L.entry (row.symm e) (col.symm x) = x
    rw [hr]
    exact col.apply_symm_apply x
  · intro x
    change L.entry (row.symm x) (col.symm e) = x
    rw [hc]
    exact row.apply_symm_apply x

private def eightQueries {n : Nat} (e a b t : Fin n) : Fin 8 → Query n :=
  ![⟨some e, some e, some t⟩, ⟨some b, some b, some a⟩,
    ⟨some a, some a, some b⟩, ⟨some e, some e, some b⟩,
    ⟨some e, some b, some b⟩, ⟨some e, some b, some a⟩,
    ⟨none, some b, some b⟩, ⟨none, none, none⟩]

private def eightRecords {n : Nat} (e a b c t : Fin n) : Fin 8 → Cell n :=
  ![(a, a), (e, t), (b, c), (a, b), (a, e), (b, e), (e, a), (e, b)]

theorem attainable_eight_of_noncommuting_identity {n : Nat} (L : Square n)
    (e a b : Fin n) (leftId : ∀ x, L.entry e x = x) (rightId : ∀ x, L.entry x e = x)
    (NC : L.entry a b ≠ L.entry b a) : Attainable L 8 := by
  let t := L.entry a b
  have hab : a ≠ b := fun h => NC (by rw [h])
  have hae : a ≠ e := fun h => NC (by rw [h, leftId, rightId])
  have hbe : b ≠ e := fun h => NC (by rw [h, leftId, rightId])
  have hta : t ≠ a := fun h => hbe ((L.rowBijective a).1 (h.trans (rightId a).symm))
  have htb : t ≠ b := fun h => hae ((L.colBijective b).1 (h.trans (leftId b).symm))
  have haa : L.entry a a ≠ t := fun h => hab ((L.rowBijective a).1 h)
  obtain ⟨c, hc⟩ := (L.rowBijective b).2 t
  have hca : c ≠ a := fun h => NC (h ▸ hc).symm
  refine ⟨eightQueries e a b t, eightRecords e a b c t, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [eightQueries, eightRecords, accepts, leftId, rightId, hc,
      show L.entry a b = t from rfl, hae, hbe, hab, hta, htb, haa, hca,
      Ne.symm hae, Ne.symm hbe, Ne.symm hab, Ne.symm hta, Ne.symm htb, Ne.symm haa,
      Ne.symm hca]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      first | omega | simp [eightQueries, eightRecords, accepts, leftId, rightId, hc, t]

private theorem isotope_of_associative_commutative_identity {n : Nat} (L : Square n)
    (r c : Fin n ≃ Fin n) (e : Fin n)
    (leftId : ∀ x, L.entry (r e) (c x) = x)
    (comm : ∀ x y, L.entry (r x) (c y) = L.entry (r y) (c x))
    (assoc : ∀ x y z,
      L.entry (r (L.entry (r x) (c y))) (c z) =
      L.entry (r x) (c (L.entry (r y) (c z)))) : AbelianIsotope L := by
  classical
  let M := reindex L r c
  let G : AbelianLaw n :=
    ⟨M.entry, e, fun x => Classical.choose ((M.colBijective x).2 e),
      assoc, comm, leftId, fun x => Classical.choose_spec ((M.colBijective x).2 e)⟩
  refine ⟨G, r.symm, c.symm, id, ⟨@r.symm.injective, r.symm.surjective⟩,
    ⟨@c.symm.injective, c.symm.surjective⟩, ⟨fun {_ _} h => h, fun y => ⟨y, rfl⟩⟩, ?_⟩
  intro x y
  change L.entry x y = L.entry (r (r.symm x)) (c (c.symm y))
  rw [r.apply_symm_apply, c.apply_symm_apply]

theorem attainable_eight_of_not_abelianIsotope {n : Nat} (hn : 3 ≤ n) (L : Square n)
    (notAbelian : ¬ AbelianIsotope L) : Attainable L 8 := by
  classical
  let o : Fin n := ⟨0, by omega⟩
  let e := L.entry o o
  let row := Equiv.ofBijective _ (L.colBijective o)
  let col := Equiv.ofBijective _ (L.rowBijective o)
  let M := reindex L row.symm col.symm
  have leftId (x) : M.entry e x = x := by
    change L.entry (row.symm e) (col.symm x) = x
    rw [show row.symm e = o from row.symm_apply_apply o]
    exact col.apply_symm_apply x
  have rightId (x) : M.entry x e = x := by
    change L.entry (row.symm x) (col.symm e) = x
    rw [show col.symm e = o from col.symm_apply_apply o]
    exact row.apply_symm_apply x
  apply attainable_reindex L row.symm col.symm
  by_cases comm : ∀ x y, M.entry x y = M.entry y x
  · have notAssoc : ¬ ∀ x y z, M.entry (M.entry x y) z = M.entry x (M.entry y z) :=
      fun assoc => notAbelian
        (isotope_of_associative_commutative_identity L row.symm col.symm e leftId comm assoc)
    push Not at notAssoc
    obtain ⟨b, y, g, failAssoc⟩ := notAssoc
    let ty := Equiv.ofBijective _ (M.rowBijective y)
    let N := reindex M (Equiv.refl _) ty.symm
    have leftNew (x) : N.entry y x = x := ty.apply_symm_apply x
    have rightNew (x) : N.entry x y = x := by
      change M.entry x (ty.symm y) = x
      rw [show ty.symm y = e from ty.symm_apply_eq.mpr (rightId y).symm, rightId]
    have noncommute : N.entry (ty b) (ty g) ≠ N.entry (ty g) (ty b) := by
      change M.entry (M.entry y b) (ty.symm (ty g)) ≠
        M.entry (M.entry y g) (ty.symm (ty b))
      rw [ty.symm_apply_apply, ty.symm_apply_apply, comm y b, comm (M.entry y g) b]
      exact failAssoc
    exact attainable_reindex M (Equiv.refl _) ty.symm
      (attainable_eight_of_noncommuting_identity N y (ty b) (ty g) leftNew rightNew noncommute)
  · push Not at comm
    obtain ⟨a, b, h⟩ := comm
    exact attainable_eight_of_noncommuting_identity M e a b leftId rightId h

private theorem triangular_factor_bound {R : Type} [CommRing R] [IsDomain R]
    {k d : Nat} (M : Matrix (Fin k) (Fin k) R) (A : Matrix (Fin k) (Fin d) R)
    (B : Matrix (Fin d) (Fin k) R) (factored : M = A * B)
    (above : ∀ i j, i < j → M i j = 0) (diag : ∀ i, M i i ≠ 0) : k ≤ d := by
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular M (fun _ _ h => above _ _ h)]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => diag i)
  have rk : M.rank = k := by simpa using Matrix.rank_of_det_ne_zero hdet
  rw [← rk, factored]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

def evaluation {R : Type} [CommRing R] {k : Nat}
    (a b c x y z : Fin k → R) : Matrix (Fin k) (Fin k) R :=
  fun i j => (a i - x j) * (b i - y j) * (c i - z j)

theorem scalar_bound_eight {R : Type} [CommRing R] [IsDomain R] {k : Nat}
    (a b c x y z : Fin k → R)
    (above : ∀ i j, i < j → evaluation a b c x y z i j = 0)
    (diag : ∀ i, evaluation a b c x y z i i ≠ 0) : k ≤ 8 := by
  let A : Matrix (Fin k) (Fin 8) R := fun i =>
    ![-1, c i, b i, a i, -(b i * c i), -(a i * c i), -(a i * b i), a i * b i * c i]
  let B : Matrix (Fin 8) (Fin k) R := fun p j =>
    ![x j * y j * z j, x j * y j, x j * z j, y j * z j, x j, y j, z j, 1] p
  apply triangular_factor_bound _ A B _ above diag
  ext i j
  rw [Matrix.mul_apply]
  simp [evaluation, A, B, Fin.sum_univ_succ]
  ring

theorem scalar_bound_seven_mul {R : Type} [CommRing R] [IsDomain R] {k : Nat}
    (a b c x y z : Fin k → R) (relation : ∀ j, z j = x j * y j)
    (above : ∀ i j, i < j → evaluation a b c x y z i j = 0)
    (diag : ∀ i, evaluation a b c x y z i i ≠ 0) : k ≤ 7 := by
  let A : Matrix (Fin k) (Fin 7) R := fun i =>
    ![-1, c i - a i * b i, b i, a i, -(b i * c i), -(a i * c i), a i * b i * c i]
  let B : Matrix (Fin 7) (Fin k) R := fun p j =>
    ![x j * y j * z j, x j * y j, x j * z j, y j * z j, x j, y j, 1] p
  apply triangular_factor_bound _ A B _ above diag
  ext i j
  rw [Matrix.mul_apply]
  simp [evaluation, A, B, Fin.sum_univ_succ, relation]
  ring

theorem scalar_bound_seven_add {R : Type} [CommRing R] [IsDomain R] {k : Nat}
    (a b c x y z : Fin k → R) (relation : ∀ j, z j = x j + y j)
    (above : ∀ i j, i < j → evaluation a b c x y z i j = 0)
    (diag : ∀ i, evaluation a b c x y z i i ≠ 0) : k ≤ 7 := by
  let A : Matrix (Fin k) (Fin 7) R := fun i =>
    ![-1, c i, b i, a i, -(b i * c i) - a i * b i, -(a i * c i) - a i * b i, a i * b i * c i]
  let B : Matrix (Fin 7) (Fin k) R := fun p j =>
    ![x j * y j * z j, x j * y j, x j * z j, y j * z j, x j, y j, 1] p
  apply triangular_factor_bound _ A B _ above diag
  ext i j
  rw [Matrix.mul_apply]
  simp [evaluation, A, B, Fin.sum_univ_succ, relation]
  ring

private def intLabel {n : Nat} : Option (Fin n) → ℤ
  | none => -1
  | some x => x.val

private theorem intLabel_injective {n : Nat} : Function.Injective (@intLabel n) := by
  intro a b h
  cases a <;> cases b <;> simp [intLabel, Fin.ext_iff] at *; assumption

private theorem scalar_bound_of_attainable {R : Type} [CommRing R] [IsDomain R]
    {n k d : Nat} {L : Square n} (h : Attainable L k)
    (row col sym : Option (Fin n) → R)
    (rowInj : Function.Injective row) (colInj : Function.Injective col)
    (symInj : Function.Injective sym)
    (bound : ∀ (a b c : Fin k → R) (w : Fin k → Cell n),
      let x j := row (some (w j).1)
      let y j := col (some (w j).2)
      let z j := sym (some (L.entry (w j).1 (w j).2))
      (∀ i j, i < j → evaluation a b c x y z i j = 0) →
      (∀ i, evaluation a b c x y z i i ≠ 0) → k ≤ d) : k ≤ d := by
  obtain ⟨q, w, own, earlier⟩ := h
  let a i := row (q i).row
  let b i := col (q i).col
  let c i := sym (q i).symbol
  let x j := row (some (w j).1)
  let y j := col (some (w j).2)
  let z j := sym (some (L.entry (w j).1 (w j).2))
  have eval (i j) : evaluation a b c x y z i j ≠ 0 ↔ accepts L (q i) (w j) := by
    simp [evaluation, a, b, c, x, y, z, accepts, mul_ne_zero_iff, sub_ne_zero,
      rowInj.eq_iff, colInj.eq_iff, symInj.eq_iff, and_assoc]
  apply bound a b c w
  · intro i j hij
    exact not_not.mp (fun hne => earlier i j hij ((eval i j).mp hne))
  · intro i
    exact (eval i i).mpr (own i)

theorem attainable_le_eight {n k : Nat} {L : Square n} (h : Attainable L k) : k ≤ 8 :=
  scalar_bound_of_attainable h intLabel intLabel intLabel
    intLabel_injective intLabel_injective intLabel_injective
    (fun a b c _ => scalar_bound_eight a b c _ _ _)

theorem exact_capacity_of_scalar_mul {R : Type} [CommRing R] [IsDomain R]
    {n : Nat} (hn : 3 ≤ n) (L : Square n) (row col sym : Option (Fin n) → R)
    (rowInj : Function.Injective row) (colInj : Function.Injective col)
    (symInj : Function.Injective sym)
    (relation : ∀ r c, sym (some (L.entry r c)) = row (some r) * col (some c)) :
    ExactCapacity L 7 := by
  refine ⟨attainable_seven hn L, fun _ h => ?_⟩
  exact scalar_bound_of_attainable h row col sym rowInj colInj symInj
    (fun a b c w => scalar_bound_seven_mul a b c _ _ _ (fun j => relation (w j).1 (w j).2))

theorem exact_capacity_of_scalar_add {R : Type} [CommRing R] [IsDomain R]
    {n : Nat} (hn : 3 ≤ n) (L : Square n) (row col sym : Option (Fin n) → R)
    (rowInj : Function.Injective row) (colInj : Function.Injective col)
    (symInj : Function.Injective sym)
    (relation : ∀ r c, sym (some (L.entry r c)) = row (some r) + col (some c)) :
    ExactCapacity L 7 := by
  refine ⟨attainable_seven hn L, fun _ h => ?_⟩
  exact scalar_bound_of_attainable h row col sym rowInj colInj symInj
    (fun a b c w => scalar_bound_seven_add a b c _ _ _ (fun j => relation (w j).1 (w j).2))

theorem exact_capacity_of_additive_labels {R : Type} [CommRing R] [IsDomain R]
    {n : Nat} (hn : 3 ≤ n) (L : Square n) (row col sym : Fin n → R)
    (rowInj : Function.Injective row) (colInj : Function.Injective col)
    (symInj : Function.Injective sym)
    (relation : ∀ r c, sym (L.entry r c) = row r + col c) : ExactCapacity L 7 := by
  let lift (f : Fin n → R) : Option (Fin n) → Polynomial R
    | none => Polynomial.X
    | some x => Polynomial.C (f x)
  have liftInj (f : Fin n → R) (inj : Function.Injective f) :
      Function.Injective (lift f) := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (Polynomial.X_ne_C (f y) h).elim
    | some x =>
      cases y with
      | none => exact (Polynomial.X_ne_C (f x) h.symm).elim
      | some y => exact congrArg some (inj (Polynomial.C_injective h))
  apply exact_capacity_of_scalar_add hn L (lift row) (lift col) (lift sym)
    (liftInj row rowInj) (liftInj col colInj) (liftInj sym symInj)
  intro r c
  change Polynomial.C (sym (L.entry r c)) = Polynomial.C (row r) + Polynomial.C (col c)
  rw [relation, map_add]

theorem exact_capacity_of_cyclic_isotope {n : Nat} (hn : 3 ≤ n) (L : Square n)
    (row col sym : Fin n ≃ Fin n)
    (table : ∀ r c, (sym (L.entry r c)).val = ((row r).val + (col c).val) % n) :
    ExactCapacity L 7 := by
  let root : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have prim : IsPrimitiveRoot root n := Complex.isPrimitiveRoot_exp n (by omega)
  have root_ne : root ≠ 0 := Complex.exp_ne_zero _
  let encode : Option (Fin n) → ℂ
    | none => 0
    | some x => root ^ x.val
  have encodeInj : Function.Injective encode := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (pow_ne_zero _ root_ne h.symm).elim
    | some x =>
      cases y with
      | none => exact (pow_ne_zero _ root_ne h).elim
      | some y => exact congrArg some (Fin.ext (prim.pow_inj x.isLt y.isLt h))
  have relabelInj (f : Fin n ≃ Fin n) :
      Function.Injective (fun x : Option (Fin n) => encode (x.map f)) := by
    intro x y h
    have eq := encodeInj h
    cases x <;> cases y <;> simp_all [f.injective.eq_iff]
  refine exact_capacity_of_scalar_mul hn L (fun x => encode (x.map row))
    (fun x => encode (x.map col)) (fun x => encode (x.map sym))
    (relabelInj row) (relabelInj col) (relabelInj sym) ?_
  intro r c
  change root ^ (sym (L.entry r c)).val = root ^ (row r).val * root ^ (col c).val
  rw [table, ← pow_add]
  set k := (row r).val + (col c).val
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]

/-- Encode a query's equality class among a finite list of record labels.
The code for an empty equality class can be any scalar outside the used labels. -/
private theorem code_queries {α R : Type} [Infinite R] {k : Nat}
    (original : Fin k → α) (encoded : Fin k → R)
    (preserves : ∀ i j, encoded i = encoded j ↔ original i = original j)
    (q : α) : ∃ value, ∀ j, value = encoded j ↔ q = original j := by
  classical
  by_cases found : ∃ j, q = original j
  · obtain ⟨i, hi⟩ := found
    exact ⟨encoded i, fun j => hi ▸ preserves i j⟩
  · have finiteRange : (Set.range encoded).Finite := Set.finite_range encoded
    obtain ⟨value, outside⟩ := finiteRange.exists_notMem
    refine ⟨value, fun j => ⟨?_, ?_⟩⟩
    · intro eq
      exact (outside ⟨j, eq.symm⟩).elim
    · intro eq
      exact (found ⟨j, eq⟩).elim

/-- A tail realization keeps the independent equality patterns on seven original
records and places each of them on at least one of the three anchor fibers. -/
structure ScalarTail {n : Nat} (L : Square n) (w : Fin 8 → Cell n) (R : Type) where
  row : Fin 7 → R
  col : Fin 7 → R
  symbol : Fin 7 → R
  anchorRow : R
  anchorCol : R
  anchorSymbol : R
  rowEq : ∀ i j, row i = row j ↔ (w i.succ).1 = (w j.succ).1
  colEq : ∀ i j, col i = col j ↔ (w i.succ).2 = (w j.succ).2
  symbolEq : ∀ i j, symbol i = symbol j ↔
    L.entry (w i.succ).1 (w i.succ).2 = L.entry (w j.succ).1 (w j.succ).2
  hitsAnchor : ∀ j, anchorRow = row j ∨ anchorCol = col j ∨ anchorSymbol = symbol j

private def GroupLabel (n : Nat) := Fin n

@[instance_reducible]
private def AbelianLaw.asAddCommGroup {n : Nat} (G : AbelianLaw n) : AddCommGroup (GroupLabel n) :=
  letI : Add (GroupLabel n) := ⟨G.add⟩
  letI : Zero (GroupLabel n) := ⟨G.zero⟩
  letI : Neg (GroupLabel n) := ⟨G.neg⟩
  { AddGroup.ofLeftAxioms G.assoc G.zero_add G.neg_add with add_comm := G.comm }

/-- The first query is translated to (0, 0, t). Every tail record is
then in the row, column, or symbol fiber of this anchor. -/
structure NormalizedTail {n : Nat} (L : Square n) (w : Fin 8 → Cell n)
    (G : Type) [AddCommGroup G] where
  row : Fin 7 → G
  col : Fin 7 → G
  symbol : Fin 7 → G
  anchor : G
  rowEq : ∀ i j, row i = row j ↔ (w i.succ).1 = (w j.succ).1
  colEq : ∀ i j, col i = col j ↔ (w i.succ).2 = (w j.succ).2
  symbolEq : ∀ i j, symbol i = symbol j ↔
    L.entry (w i.succ).1 (w i.succ).2 = L.entry (w j.succ).1 (w j.succ).2
  addition : ∀ j, symbol j = row j + col j
  hits : ∀ j, row j = 0 ∨ col j = 0 ∨ symbol j = anchor

theorem normalized_tail_of_abelian {n : Nat} {L : Square n} {q : Fin 8 → Query n}
    {w : Fin 8 → Cell n} (iso : AbelianIsotope L) (productive : Productive L q w) :
    ∃ (G : Type) (g : AddCommGroup G), Nonempty (@NormalizedTail n L w G g) := by
  classical
  obtain ⟨law, ρ, κ, σ, rowBij, colBij, symBij, table⟩ := iso
  let group : AddCommGroup (GroupLabel n) := law.asAddCommGroup
  let encode (f : Fin n → Fin n) : Option (Fin n) → GroupLabel n × ℤ
    | none => (0, 1)
    | some x => (f x, 0)
  have inj (f : Fin n → Fin n) (hf : Bijective f) : Function.Injective (encode f) := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h) |>.elim
    | some x =>
      cases y with
      | none => exact (by decide : (0 : ℤ) ≠ 1) (congrArg Prod.snd h) |>.elim
      | some y => exact congrArg some (hf.1 (congrArg Prod.fst h))
  let ar := encode ρ (q 0).row
  let ac := encode κ (q 0).col
  let az := encode σ (q 0).symbol
  let r (j : Fin 7) := encode ρ (some (w j.succ).1) - ar
  let c (j : Fin 7) := encode κ (some (w j.succ).2) - ac
  let z (j : Fin 7) := encode σ (some (L.entry (w j.succ).1 (w j.succ).2)) - ar - ac
  refine ⟨GroupLabel n × ℤ, inferInstance, ⟨⟨r, c, z, az - ar - ac, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i j
    simp [r, sub_left_inj, (inj ρ rowBij).eq_iff]
  · intro i j
    simp [c, sub_left_inj, (inj κ colBij).eq_iff]
  · intro i j
    simp [z, sub_left_inj, (inj σ symBij).eq_iff]
  · intro j
    have sum : encode σ (some (L.entry (w j.succ).1 (w j.succ).2)) =
        encode ρ (some (w j.succ).1) + encode κ (some (w j.succ).2) := by
      apply Prod.ext
      · exact table _ _
      · rfl
    dsimp only [r, c, z]
    rw [sum]
    abel
  · intro j
    have earlier := productive.2 0 j.succ (Fin.succ_pos j)
    have rowZero : r j = 0 ↔ (q 0).row = some (w j.succ).1 := by
      simpa [r, ar, sub_eq_zero, (inj ρ rowBij).eq_iff] using
        (eq_comm : some (w j.succ).1 = (q 0).row ↔ (q 0).row = some (w j.succ).1)
    have colZero : c j = 0 ↔ (q 0).col = some (w j.succ).2 := by
      simpa [c, ac, sub_eq_zero, (inj κ colBij).eq_iff] using
        (eq_comm : some (w j.succ).2 = (q 0).col ↔ (q 0).col = some (w j.succ).2)
    have symAnchor : z j = az - ar - ac ↔
        (q 0).symbol = some (L.entry (w j.succ).1 (w j.succ).2) := by
      simp only [z, az, sub_left_inj, (inj σ symBij).eq_iff]
      exact eq_comm
    rw [rowZero, colZero, symAnchor]
    by_contra h
    exact earlier ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)),
      fun e => h (Or.inr (Or.inr e))⟩

inductive Fiber where
  | row | col | symbol
  deriving DecidableEq

def fiberPoint {G : Type} [AddCommGroup G] (t : G) : Fiber → G → G × G × G
  | .row, u => (0, u, u)
  | .col, u => (u, 0, u)
  | .symbol, u => (u, t - u, t)

theorem NormalizedTail.in_fiber {n : Nat} {L : Square n} {w : Fin 8 → Cell n}
    {G : Type} [AddCommGroup G] (tail : NormalizedTail L w G) (j : Fin 7) :
    ∃ f u, fiberPoint tail.anchor f u = (tail.row j, tail.col j, tail.symbol j) := by
  have hsum := tail.addition j
  rcases tail.hits j with h | h | h
  · refine ⟨.row, tail.col j, ?_⟩
    rw [h, zero_add] at hsum
    simp [fiberPoint, h, hsum]
  · refine ⟨.col, tail.row j, ?_⟩
    rw [h, add_zero] at hsum
    simp [fiberPoint, h, hsum]
  · refine ⟨.symbol, tail.row j, ?_⟩
    rw [← add_sub_cancel_left (tail.row j) (tail.col j), ← hsum, h]
    simp [fiberPoint]

theorem Productive.records_injective {n k : Nat} {L : Square n}
    {q : Fin k → Query n} {w : Fin k → Cell n} (productive : Productive L q w) :
    Function.Injective w := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (productive.2 i j hij (h ▸ productive.1 i)).elim
  · exact hij
  · exact (productive.2 j i hij (h ▸ productive.1 j)).elim

theorem NormalizedTail.points_injective {n : Nat} {L : Square n} {q : Fin 8 → Query n}
    {w : Fin 8 → Cell n} {G : Type} [AddCommGroup G] (tail : NormalizedTail L w G)
    (productive : Productive L q w) :
    Function.Injective (fun j => (tail.row j, tail.col j, tail.symbol j)) := by
  intro i j h
  have eq : w i.succ = w j.succ := Prod.ext
    ((tail.rowEq i j).mp (congrArg Prod.fst h))
    ((tail.colEq i j).mp (congrArg (fun p => p.2.1) h))
  exact Fin.succ_injective _ (productive.records_injective eq)

/-- Outside the anchor orbit, each fixed point with all three families
represented consumes three different original records. -/
theorem NormalizedTail.three_times_full_fixed_le {n : Nat} {L : Square n}
    {w : Fin 8 → Cell n} {G : Type} [AddCommGroup G]
    [DecidableEq G] (tail : NormalizedTail L w G)
    (fixed : Finset G) (indices : Finset (Fin 7))
    (outside : ∀ u ∈ fixed, u ≠ 0 ∧ u ≠ tail.anchor ∧ tail.anchor - u = u)
    (full : ∀ u ∈ fixed, ∀ f, ∃ j : (↑indices : Type), fiberPoint tail.anchor f u =
      (tail.row j, tail.col j, tail.symbol j)) : 3 * fixed.card ≤ indices.card := by
  classical
  let family : Fin 3 → Fiber := ![Fiber.row, Fiber.col, Fiber.symbol]
  have witness (p : {u // u ∈ fixed} × Fin 3) := full p.1.val p.1.property (family p.2)
  let lookup (p : {u // u ∈ fixed} × Fin 3) := Classical.choose (witness p)
  have lookupInj : Function.Injective lookup := by
    rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨v, hv⟩, j⟩ eq
    obtain ⟨u0, ut, uf⟩ := outside u hu
    obtain ⟨v0, vt, vf⟩ := outside v hv
    have a := Classical.choose_spec (witness (⟨u, hu⟩, i))
    have b := Classical.choose_spec (witness (⟨v, hv⟩, j))
    change lookup (⟨u, hu⟩, i) = lookup (⟨v, hv⟩, j) at eq
    change fiberPoint tail.anchor (family i) u =
      (tail.row (lookup (⟨u, hu⟩, i)), tail.col (lookup (⟨u, hu⟩, i)),
        tail.symbol (lookup (⟨u, hu⟩, i))) at a
    change fiberPoint tail.anchor (family j) v =
      (tail.row (lookup (⟨v, hv⟩, j)), tail.col (lookup (⟨v, hv⟩, j)),
        tail.symbol (lookup (⟨v, hv⟩, j))) at b
    rw [eq] at a
    have eqPoint := a.trans b.symm
    fin_cases i <;> fin_cases j <;>
      simp [family, fiberPoint, uf, vf, u0, v0, Ne.symm u0, Ne.symm v0] at eqPoint ⊢ <;>
      tauto
  have card := Fintype.card_le_of_injective lookup lookupInj
  simpa [Nat.mul_comm] using card

def fiberCoordinates {R : Type} (center anchor : R) (turn : R → R) :
    Fiber → R → R × R × R
  | .row, u => (center, u, u)
  | .col, u => (u, center, u)
  | .symbol, u => (u, turn u, anchor)

/-- Which family pairs compare their parameters directly on a common axis. -/
def Fiber.comparesDirectly (a b : Fiber) : Prop :=
  a = b ∨ a = .row ∧ b = .col ∨ a = .col ∧ b = .row ∨
    a = .col ∧ b = .symbol ∨ a = .symbol ∧ b = .col

private def orbitLabels {G : Type} [AddCommGroup G] (t u : G) : Set G :=
  {v | v = u ∨ v = t - u}

private theorem orbitLabels_eq_iff {G : Type} [AddCommGroup G] (t u v : G) :
    orbitLabels t u = orbitLabels t v ↔ u = v ∨ u = t - v := by
  constructor
  · intro eq
    have mem : u ∈ orbitLabels t u := Or.inl rfl
    change u ∈ orbitLabels t v
    exact eq ▸ mem
  · rintro (rfl | eq)
    · rfl
    · subst u
      have turnTwice : t - (t - v) = v := by abel
      ext x
      change (x = t - v ∨ x = t - (t - v)) ↔ (x = v ∨ x = t - v)
      rw [turnTwice, or_comm]

/-- Choose two Boolean labels on every two-element orbit, consistently
for both possible sources of the orbit. -/
private theorem orbit_sides {G : Type} [AddCommGroup G] (t : G) :
    ∃ side : G → Bool, ∀ u v, t - u ≠ u → orbitLabels t u = orbitLabels t v →
      (side u = side v ↔ u = v) ∧ (side u ≠ side v ↔ u = t - v) := by
  classical
  let representative (s : Set G) := if h : s.Nonempty then Classical.choose h else 0
  have member (u : G) : representative (orbitLabels t u) ∈ orbitLabels t u := by
    have hn : (orbitLabels t u).Nonempty := ⟨u, Or.inl rfl⟩
    simpa only [representative, dite_eq_left hn] using Classical.choose_spec hn
  let side (u : G) : Bool := decide (u = representative (orbitLabels t u))
  have separated (u : G) (hu : t - u ≠ u) : side u ≠ side (t - u) := by
    have same : orbitLabels t (t - u) = orbitLabels t u :=
      (orbitLabels_eq_iff t (t - u) u).mpr (Or.inr rfl)
    have whereRep := member u
    change representative (orbitLabels t u) = u ∨
      representative (orbitLabels t u) = t - u at whereRep
    unfold side
    rw [same]
    rcases whereRep with rep | rep
    · simp [rep, hu]
    · simp [rep, Ne.symm hu]
  refine ⟨side, ?_⟩
  intro u v hu same
  rcases (orbitLabels_eq_iff t u v).mp same with rfl | uv
  · simp [Ne.symm hu]
  · have turnTwice : t - (t - v) = v := by abel
    have vu : t - u = v := by rw [uv, turnTwice]
    have different : side u ≠ side v := by simpa only [vu] using separated u hu
    exact ⟨⟨fun h => (different h).elim, fun h => congrArg side h⟩, ⟨fun _ => uv, fun _ => different⟩⟩

/-- A fixed point that misses a family can be assigned to a two-element
target orbit. Only the row/symbol pair can require opposite sides. -/
private theorem sides_for_incomplete_fixed {k : Nat} (family : Fin k → Fiber)
    (active : Fin k → Prop) (incomplete : ¬ ∀ f, ∃ i, active i ∧ family i = f) :
    ∃ side : Fin k → Bool,
      (∀ i j, active i → active j → (family i).comparesDirectly (family j) → side i = side j) ∧
      (∀ i j, active i → active j → family i = .row → family j = .symbol → side i ≠ side j) := by
  classical
  by_cases hasCol : ∃ i, active i ∧ family i = .col
  · refine ⟨fun _ => false, fun _ _ _ _ _ => rfl, ?_⟩
    intro i j hi hj rowI symJ _
    apply incomplete
    intro f
    cases f
    · exact ⟨i, hi, rowI⟩
    · exact hasCol
    · exact ⟨j, hj, symJ⟩
  · let side (i : Fin k) := decide (family i = .symbol)
    have noCol (i : Fin k) (hi : active i) : family i ≠ .col := fun h => hasCol ⟨i, hi, h⟩
    refine ⟨side, ?_, ?_⟩
    · intro i j hi hj compared
      have eq : family i = family j := by simpa [Fiber.comparesDirectly, noCol i hi, noCol j hj] using compared
      simp [side, eq]
    · intro i j _ _ rowI symJ
      simp [side, rowI, symJ]

private def rationalAnchor (distinct : Bool) : ℚ := if distinct then 4 else 1

private def rationalPair (distinct : Bool) (index : Nat) (side : Bool) : ℚ :=
  if side then (index : ℚ) + 5 else rationalAnchor distinct / ((index : ℚ) + 5)

private theorem rationalPair_large (distinct : Bool) (index : Nat) :
    4 < rationalPair distinct index true := by
  have h : (0 : ℚ) ≤ index := by positivity
  simp [rationalPair]
  linarith

private theorem rationalPair_small (distinct : Bool) (index : Nat) :
    0 < rationalPair distinct index false ∧ rationalPair distinct index false < 1 := by
  have h : (0 : ℚ) ≤ index := by positivity
  have pos : (0 : ℚ) < (index : ℚ) + 5 := by positivity
  have ha : rationalAnchor distinct ≤ 4 := by cases distinct <;> norm_num [rationalAnchor]
  have hb : 0 < rationalAnchor distinct := by cases distinct <;> norm_num [rationalAnchor]
  simp only [rationalPair, Bool.false_eq_true, ↓reduceIte]
  exact ⟨div_pos hb pos, (div_lt_iff₀ pos).mpr (by linarith)⟩

private theorem rationalPair_turn (distinct : Bool) (index : Nat) (side : Bool) :
    rationalAnchor distinct / rationalPair distinct index side =
      rationalPair distinct index (!side) := by
  have ha : rationalAnchor distinct ≠ 0 := by cases distinct <;> norm_num [rationalAnchor]
  cases side <;> simp [rationalPair, div_div_eq_mul_div, ha]

private theorem rationalPair_eq {distinct : Bool} {i j : Nat} {side other : Bool} :
    rationalPair distinct i side = rationalPair distinct j other ↔ i = j ∧ side = other := by
  constructor
  · intro eq
    cases side <;> cases other
    · have h := congrArg (fun x => rationalAnchor distinct / x) eq
      simp only [rationalPair_turn, Bool.not_false] at h
      simp only [rationalPair, ↓reduceIte, add_left_inj, Nat.cast_inj] at h
      exact ⟨h, rfl⟩
    · have hi := (rationalPair_small distinct i).2
      have hj := rationalPair_large distinct j
      linarith
    · have hi := rationalPair_large distinct i
      have hj := (rationalPair_small distinct j).2
      linarith
    · simp only [rationalPair, ↓reduceIte, add_left_inj, Nat.cast_inj] at eq
      exact ⟨eq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem rationalPair_ne_middle (distinct : Bool) (i : Nat) (side : Bool)
    {x : ℚ} (lo : 1 ≤ x) (hi : x ≤ 4) : rationalPair distinct i side ≠ x := by
  intro eq
  cases side
  · have h := (rationalPair_small distinct i).2
    linarith
  · have h := rationalPair_large distinct i
    linarith

private theorem rationalPair_pos (distinct : Bool) (i : Nat) (side : Bool) :
    0 < rationalPair distinct i side := by
  cases side
  · exact (rationalPair_small distinct i).1
  · have h := rationalPair_large distinct i
    linarith

private inductive OrbitCode where
  | anchor (upper : Bool)
  | fixed (positive : Bool)
  | pair (orbit : Nat) (upper : Bool)
  deriving DecidableEq

private def OrbitCode.valid (distinct : Bool) : OrbitCode → Prop
  | .anchor upper | .fixed upper => upper = true → distinct = true
  | .pair .. => True

private def OrbitCode.turn (distinct : Bool) : OrbitCode → OrbitCode
  | .anchor upper => .anchor (distinct && !upper)
  | .fixed sign => .fixed sign
  | .pair orbit upper => .pair orbit (!upper)

private def OrbitCode.scalar (distinct : Bool) : OrbitCode → ℚ
  | .anchor upper => if upper then rationalAnchor distinct else 1
  | .fixed positive => if positive then 2 else if distinct then -2 else -1
  | .pair orbit upper => rationalPair distinct orbit upper

private theorem OrbitCode.turn_valid {distinct : Bool} {c : OrbitCode}
    (h : c.valid distinct) : (c.turn distinct).valid distinct := by
  cases c <;> simp_all [OrbitCode.turn, OrbitCode.valid]

private theorem OrbitCode.scalar_turn {distinct : Bool} {c : OrbitCode}
    (h : c.valid distinct) :
    (c.turn distinct).scalar distinct = rationalAnchor distinct / c.scalar distinct := by
  cases c with
  | anchor upper => cases distinct <;> cases upper <;>
      norm_num [OrbitCode.turn, OrbitCode.valid, OrbitCode.scalar, rationalAnchor] at *
  | fixed positive => cases distinct <;> cases positive <;>
      norm_num [OrbitCode.turn, OrbitCode.valid, OrbitCode.scalar, rationalAnchor] at *
  | pair index upper => exact (rationalPair_turn distinct index upper).symm

private theorem OrbitCode.scalar_nonzero (distinct : Bool) (c : OrbitCode) :
    c.scalar distinct ≠ 0 := by
  cases c with
  | anchor upper => cases distinct <;> cases upper <;> norm_num [OrbitCode.scalar, rationalAnchor]
  | fixed positive => cases distinct <;> cases positive <;> norm_num [OrbitCode.scalar]
  | pair index upper => exact ne_of_gt (rationalPair_pos distinct index upper)

private theorem OrbitCode.scalar_injective {distinct : Bool} {x y : OrbitCode}
    (hx : x.valid distinct) (hy : y.valid distinct)
    (eq : x.scalar distinct = y.scalar distinct) : x = y := by
  have pair_anchor (i : Nat) (b a : Bool) :
      rationalPair distinct i b ≠ (OrbitCode.anchor a).scalar distinct := by
    apply rationalPair_ne_middle
    all_goals cases distinct <;> cases a <;> norm_num [OrbitCode.scalar, rationalAnchor]
  have pair_fixed (i : Nat) (b positive : Bool) :
      rationalPair distinct i b ≠ (OrbitCode.fixed positive).scalar distinct := by
    cases positive
    · have pos := rationalPair_pos distinct i b
      have neg : (OrbitCode.fixed false).scalar distinct < 0 := by
        cases distinct <;> norm_num [OrbitCode.scalar]
      intro eq
      linarith
    · apply rationalPair_ne_middle <;> norm_num [OrbitCode.scalar]
  cases x <;> cases y
  case anchor.anchor a b =>
    cases distinct <;> cases a <;> cases b <;>
      norm_num [OrbitCode.scalar, OrbitCode.valid, rationalAnchor] at *
  case fixed.fixed a b =>
    cases distinct <;> cases a <;> cases b <;>
      norm_num [OrbitCode.scalar, OrbitCode.valid] at *
  case anchor.fixed a b =>
    cases distinct <;> cases a <;> cases b <;>
      norm_num [OrbitCode.scalar, OrbitCode.valid, rationalAnchor] at *
  case fixed.anchor a b =>
    cases distinct <;> cases a <;> cases b <;>
      norm_num [OrbitCode.scalar, OrbitCode.valid, rationalAnchor] at *
  case pair.anchor i b a => exact (pair_anchor i b a eq).elim
  case anchor.pair a i b => exact (pair_anchor i b a eq.symm).elim
  case pair.fixed i b p => exact (pair_fixed i b p eq).elim
  case fixed.pair p i b => exact (pair_fixed i b p eq.symm).elim
  case pair.pair i b j d =>
    obtain ⟨rfl, rfl⟩ := rationalPair_eq.mp eq
    rfl

private noncomputable def fullFixedPoints {G : Type} [AddCommGroup G] [DecidableEq G] (t : G)
    (family : Fin 7 → Fiber) (param : Fin 7 → G) : Finset G := by
  classical
  exact (Finset.univ.image param).filter fun u =>
    u ≠ 0 ∧ u ≠ t ∧ t - u = u ∧ ∀ f, ∃ i, param i = u ∧ family i = f

private theorem mem_fullFixedPoints {G : Type} [AddCommGroup G] [DecidableEq G] (t : G)
    (family : Fin 7 → Fiber) (param : Fin 7 → G) (u : G) :
    u ∈ fullFixedPoints t family param ↔
      u ≠ 0 ∧ u ≠ t ∧ t - u = u ∧ ∀ f, ∃ i, param i = u ∧ family i = f := by
  classical
  simp only [fullFixedPoints, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨let ⟨i, hi, _⟩ := h.2.2.2 Fiber.row; ⟨i, hi⟩, h⟩⟩

private theorem finite_label_codes {A : Type} (f : Fin 7 → A) :
    ∃ key : Fin 7 → Nat, ∀ i j, key i = key j ↔ f i = f j := by
  classical
  let finType : Fintype (Set.range f) := (Set.finite_range f).fintype
  let eq := Fintype.equivFin (Set.range f)
  let key (i : Fin 7) := (eq ⟨f i, ⟨i, rfl⟩⟩).val
  refine ⟨key, fun i j => ?_⟩
  rw [show key i = key j ↔ eq ⟨f i, ⟨i, rfl⟩⟩ = eq ⟨f j, ⟨j, rfl⟩⟩ from Fin.val_inj,
    eq.injective.eq_iff]
  exact Subtype.ext_iff

private theorem fix_codes {G : Type} [DecidableEq G] (fixed : Finset G) (distinct : Bool)
    (capacity : fixed.card ≤ if distinct then 2 else 1) :
    ∃ code : G → Bool, (fixed : Set G).InjOn code ∧
      ∀ u ∈ fixed, code u = true → distinct = true := by
  classical
  let index := Fintype.equivFin (↑fixed : Type)
  have limit : ∀ u : (↑fixed : Type), (index u).val < if distinct then 2 else 1 := by
    intro u
    apply (index u).isLt.trans_le
    simpa using capacity
  let code (u : G) := if h : u ∈ fixed then decide ((index ⟨u, h⟩).val = 1) else false
  refine ⟨code, ?_, ?_⟩
  · intro u hu v hv equal
    change u ∈ fixed at hu
    change v ∈ fixed at hv
    simp only [code, dite_eq_left hu, dite_eq_left hv, decide_eq_decide] at equal
    have h₁ := limit ⟨u, hu⟩
    have h₂ := limit ⟨v, hv⟩
    have codeEq : (index ⟨u, hu⟩).val = (index ⟨v, hv⟩).val := by
      cases distinct <;> simp at h₁ h₂ <;> omega
    exact congrArg Subtype.val (index.injective (Fin.ext codeEq))
  · intro u hu h
    simp only [code, dite_eq_left hu, decide_eq_true_eq] at h
    have lt := limit ⟨u, hu⟩
    cases distinct <;> simp_all

private theorem multiplicative_orbit_codes {G : Type} [AddCommGroup G] [DecidableEq G]
    (t : G) (family : Fin 7 → Fiber) (param : Fin 7 → G)
    (capacity : (fullFixedPoints t family param).card ≤ if t = 0 then 1 else 2) :
    let distinct : Bool := decide (t ≠ 0)
    ∃ code : Fin 7 → OrbitCode,
      (∀ i, (code i).valid distinct) ∧
      (∀ i, code i = .anchor false ↔ param i = 0) ∧
      (∀ i, code i = .anchor distinct ↔ param i = t) ∧
      (∀ i j, (family i).comparesDirectly (family j) →
        (code i = code j ↔ param i = param j)) ∧
      (∀ i j, family i = .row → family j = .symbol →
        (code i = (code j).turn distinct ↔ param i = t - param j)) := by
  classical
  let distinct : Bool := decide (t ≠ 0)
  let fixed := fullFixedPoints t family param
  have cap : fixed.card ≤ if distinct then 2 else 1 := by
    by_cases h : t = 0 <;> simpa [distinct, fixed, h] using capacity
  obtain ⟨fixedSide, fixedInj, fixedValid⟩ := fix_codes fixed distinct cap
  obtain ⟨index, indexEq⟩ := finite_label_codes (fun i => orbitLabels t (param i))
  obtain ⟨orbitSide, orbitSides⟩ := orbit_sides t
  let full (u : G) := ∀ f, ∃ i, param i = u ∧ family i = f
  let incompleteSide (u : G) : Fin 7 → Bool :=
    if h : ¬ full u then
      Classical.choose (sides_for_incomplete_fixed family (fun i => param i = u) h)
    else fun _ => false
  have incompleteSpec (u : G) (h : ¬ full u) :=
    Classical.choose_spec (sides_for_incomplete_fixed family (fun i => param i = u) h)
  have fixedMem (u : G) : u ∈ fixed ↔ u ≠ 0 ∧ u ≠ t ∧ t - u = u ∧ full u :=
    mem_fullFixedPoints t family param u
  let anchored (i : Fin 7) := param i = 0 ∨ param i = t
  let side (i : Fin 7) := if t - param i = param i then incompleteSide (param i) i
    else orbitSide (param i)
  let code (i : Fin 7) :=
    if anchored i then OrbitCode.anchor (decide (param i ≠ 0))
    else if param i ∈ fixed then OrbitCode.fixed (fixedSide (param i))
    else OrbitCode.pair (index i) (side i)
  have same (i j : Fin 7) : index i = index j ↔ param i = param j ∨ param i = t - param j :=
    (indexEq i j).trans (orbitLabels_eq_iff t _ _)
  have turnTwice (u : G) : t - (t - u) = u := by abel
  have sameAnchored (i j : Fin 7) (h : index i = index j) : anchored i ↔ anchored j := by
    rcases (same i j).mp h with h | h
    · simp [anchored, h]
    · simp only [anchored, h, sub_eq_zero]
      have hh : t - param j = t ↔ param j = 0 := by
        nth_rw 2 [← sub_zero t]
        exact sub_right_inj
      rw [hh, or_comm, eq_comm (a := t)]
  have sameFixed (i j : Fin 7) (h : index i = index j) :
      param i ∈ fixed ↔ param j ∈ fixed := by
    constructor
    · intro hi
      rcases (same i j).mp h with he | he
      · rwa [he] at hi
      · have hv := (fixedMem _).mp hi |>.2.2.1
        have ident : param j = param i := (by simpa only [he, turnTwice] using hv : param j = t - param j).trans he.symm
        rwa [ident]
    · intro hj
      rcases (same i j).mp h with he | he
      · rwa [he]
      · rw [he, ((fixedMem _).mp hj).2.2.1]
        exact hj
  have rejectFixed (i j : Fin 7) (ne : param i ≠ param j)
      (hi : param i ∈ fixed) (hj : param j ∈ fixed) :
      fixedSide (param i) ≠ fixedSide (param j) :=
    fun eq => ne (fixedInj hi hj eq)
  have codeAnchorEq (i : Fin 7) (hi : anchored i) :
      (decide (param i ≠ 0) = distinct ↔ param i = t) := by
    rcases hi with h | h
    · have zeroIff : (0 : G) = t ↔ t = 0 := eq_comm
      simp [h, distinct, zeroIff]
    · simp [h, distinct]
  have anchorDirect (i j : Fin 7) (hi : anchored i) (hj : anchored j) :
      decide (param i ≠ 0) = decide (param j ≠ 0) ↔ param i = param j := by
    have zeroIff : (0 : G) = t ↔ t = 0 := eq_comm
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      simp [hi, hj, zeroIff]
  have anchorCross (i j : Fin 7) (hi : anchored i) (hj : anchored j) :
      decide (param i ≠ 0) = (distinct && !decide (param j ≠ 0)) ↔
        param i = t - param j := by
    have zeroIff : (0 : G) = t ↔ t = 0 := eq_comm
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      by_cases ht : t = 0 <;> simp [hi, hj, distinct, ht, zeroIff]
  have pairSides (i j : Fin 7) (hi : ¬ anchored i) (hf : param i ∉ fixed)
      (sameOrbit : index i = index j) :
      ((family i).comparesDirectly (family j) → (side i = side j ↔ param i = param j)) ∧
        (family i = .row → family j = .symbol → (side i ≠ side j ↔ param i = t - param j)) := by
    by_cases hfix : t - param i = param i
    · have eq : param j = param i := by
        rcases (same i j).mp sameOrbit with eq | eq
        · exact eq.symm
        · exact (by simpa only [eq, turnTwice] using hfix : param j = t - param j).trans eq.symm
      have hfixj : t - param j = param j := by rw [eq, hfix]
      have incomplete : ¬ full (param i) := by
        intro h
        exact hf ((fixedMem _).mpr ⟨fun hz => hi (Or.inl hz), fun ht => hi (Or.inr ht), hfix, h⟩)
      have spec := incompleteSpec (param i) incomplete
      simp only [side, hfix, hfixj, ite_eq_left, eq]
      rw [show incompleteSide (param i) =
          Classical.choose
            (sides_for_incomplete_fixed family (fun k => param k = param i) incomplete) by
        simp only [incompleteSide, dite_eq_left incomplete]]
      exact ⟨fun h => iff_of_true (spec.1 i j rfl eq h) trivial,
        fun h₁ h₂ => iff_of_true (spec.2 i j rfl eq h₁ h₂) trivial⟩
    · have hfixj : t - param j ≠ param j := by
        intro hj
        apply hfix
        rcases (same i j).mp sameOrbit with he | he <;> simp [he, hj]
      have spec := orbitSides (param i) (param j) hfix ((indexEq i j).mp sameOrbit)
      simp only [side, ite_eq_right hfix, ite_eq_right hfixj]
      exact ⟨fun _ => spec.1, fun _ _ => spec.2⟩
  refine ⟨code, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : anchored i
    · simp only [code, hi, ite_true, OrbitCode.valid, decide_eq_true_eq]
      intro h
      rcases hi with eq | eq
      · exact (h eq).elim
      · simpa [distinct, eq] using h
    · by_cases hf : param i ∈ fixed
      · simpa [code, distinct, hi, hf, OrbitCode.valid] using fixedValid (param i) hf
      · simp [code, hi, hf, OrbitCode.valid]
  · intro i
    by_cases hi : anchored i
    · simp [code, hi]
    · by_cases hf : param i ∈ fixed <;>
        simp [code, hi, hf, show param i ≠ 0 from fun h => hi (Or.inl h)]
  · intro i
    by_cases hi : anchored i
    · simpa only [code, hi, ite_true, OrbitCode.anchor.injEq] using codeAnchorEq i hi
    · by_cases hf : param i ∈ fixed <;>
        simp [code, hi, hf, show param i ≠ t from fun h => hi (Or.inr h)]
  · intro i j families
    by_cases horbit : index i = index j
    · by_cases hi : anchored i
      · have hj := (sameAnchored i j horbit).mp hi
        simpa [code, hi, hj] using anchorDirect i j hi hj
      · have hj := mt (sameAnchored i j horbit).mpr hi
        by_cases hfi : param i ∈ fixed
        · have hfj := (sameFixed i j horbit).mp hfi
          simp only [code, hi, hj, hfi, hfj, ite_false, ite_true, OrbitCode.fixed.injEq]
          exact ⟨fixedInj hfi hfj, congrArg fixedSide⟩
        · have hfj := mt (sameFixed i j horbit).mpr hfi
          simpa [code, hi, hj, hfi, hfj, horbit] using (pairSides i j hi hfi horbit).1 families
    · have ne : param i ≠ param j := fun h => horbit ((same i j).mpr (Or.inl h))
      by_cases hi : anchored i <;> by_cases hj : anchored j
      · exact (horbit ((same i j).mpr (by
          rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]))).elim
      all_goals
        by_cases hfi : param i ∈ fixed <;> by_cases hfj : param j ∈ fixed <;>
          simp [code, hi, hj, hfi, hfj, horbit, ne, rejectFixed i j ne]
  · intro i j rowI symJ
    by_cases horbit : index i = index j
    · by_cases hi : anchored i
      · have hj := (sameAnchored i j horbit).mp hi
        simpa only [code, hi, hj, ite_true, OrbitCode.turn, OrbitCode.anchor.injEq] using
          anchorCross i j hi hj
      · have hj := mt (sameAnchored i j horbit).mpr hi
        by_cases hfi : param i ∈ fixed
        · have hfj := (sameFixed i j horbit).mp hfi
          rw [((fixedMem _).mp hfj).2.2.1]
          simp only [code, hi, hj, hfi, hfj, ite_false, ite_true, OrbitCode.turn, OrbitCode.fixed.injEq]
          exact ⟨fixedInj hfi hfj, congrArg fixedSide⟩
        · have hfj := mt (sameFixed i j horbit).mpr hfi
          simpa [code, hi, hj, hfi, hfj, horbit, OrbitCode.turn, Bool.eq_not_iff] using
            (pairSides i j hi hfi horbit).2 rowI symJ
    · have ne : param i ≠ t - param j := fun h => horbit ((same i j).mpr (Or.inr h))
      have ne' : param i ≠ param j := fun h => horbit ((same i j).mpr (Or.inl h))
      by_cases hi : anchored i <;> by_cases hj : anchored j
      · exact (horbit ((same i j).mpr (by
          rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]))).elim
      all_goals
        by_cases hfi : param i ∈ fixed <;> by_cases hfj : param j ∈ fixed <;>
          simp [code, hi, hj, hfi, hfj, horbit, ne, OrbitCode.turn, rejectFixed i j ne']

theorem scalar_tail_of_fiber_parameters {n : Nat} {L : Square n} {w : Fin 8 → Cell n}
    {G : Type} [AddCommGroup G] (tail : NormalizedTail L w G) {R : Type}
    (family : Fin 7 → Fiber) (param : Fin 7 → G)
    (source : ∀ j, fiberPoint tail.anchor (family j) (param j) =
      (tail.row j, tail.col j, tail.symbol j))
    (center anchor : R) (turn : R → R) (involutive : Function.Involutive turn)
    (centerTurn : turn center = anchor) (value : Fin 7 → R)
    (zeroEq : ∀ i, value i = center ↔ param i = 0)
    (anchorEq : ∀ i, value i = anchor ↔ param i = tail.anchor)
    (direct : ∀ i j, (family i).comparesDirectly (family j) →
      (value i = value j ↔ param i = param j))
    (cross : ∀ i j, family i = .row → family j = .symbol →
      (value i = turn (value j) ↔ param i = tail.anchor - param j))
    (law : R → R → R)
    (fiberLaw : ∀ j, let position := fiberCoordinates center anchor turn (family j) (value j)
      position.2.2 = law position.1 position.2.1) :
    ∃ result : ScalarTail L w R,
      result.anchorRow = center ∧ result.anchorCol = center ∧ result.anchorSymbol = anchor ∧
      ∀ j, result.symbol j = law (result.row j) (result.col j) := by
  let point j := fiberCoordinates center anchor turn (family j) (value j)
  have sourceEq (i : Fin 7) :
      fiberCoordinates 0 tail.anchor (fun u => tail.anchor - u) (family i) (param i) =
        (tail.row i, tail.col i, tail.symbol i) := by
    cases h : family i <;> simpa [fiberCoordinates, fiberPoint, h] using source i
  have turnCenter (i : Fin 7) : turn (value i) = center ↔ value i = anchor := by
    rw [← centerTurn, ← involutive.eq_iff]
  have srcCenter (i : Fin 7) : tail.anchor - param i = 0 ↔ param i = tail.anchor := by
    rw [sub_eq_zero, eq_comm]
  have zeroRev (i : Fin 7) : center = value i ↔ 0 = param i := by
    rw [eq_comm (a := center), eq_comm (a := 0), zeroEq]
  have anchorRev (i : Fin 7) : anchor = value i ↔ tail.anchor = param i := by
    rw [eq_comm (a := anchor), eq_comm (a := tail.anchor), anchorEq]
  have turnRev (i : Fin 7) : center = turn (value i) ↔ 0 = tail.anchor - param i := by
    rw [eq_comm (a := center), eq_comm (a := 0), turnCenter, srcCenter, anchorEq]
  have sameAxis (i j : Fin 7) :
      ((point i).1 = (point j).1 ↔ tail.row i = tail.row j) ∧
      ((point i).2.1 = (point j).2.1 ↔ tail.col i = tail.col j) ∧
      ((point i).2.2 = (point j).2.2 ↔ tail.symbol i = tail.symbol j) := by
    have ir := congrArg Prod.fst (sourceEq i)
    have ic := congrArg (fun p => p.2.1) (sourceEq i)
    have iz := congrArg (fun p => p.2.2) (sourceEq i)
    have jr := congrArg Prod.fst (sourceEq j)
    have jc := congrArg (fun p => p.2.1) (sourceEq j)
    have jz := congrArg (fun p => p.2.2) (sourceEq j)
    dsimp only at ir ic iz jr jc jz
    rw [← ir, ← ic, ← iz, ← jr, ← jc, ← jz]
    have dij := direct i j
    have cij := cross i j
    have cji (hj : family j = .row) (hi : family i = .symbol) :
        turn (value i) = value j ↔ tail.anchor - param i = param j := by
      rw [eq_comm (a := turn (value i)), eq_comm (a := tail.anchor - param i)]
      exact cross j i hj hi
    cases a : family i <;> cases b : family j <;>
      simp [point, fiberCoordinates, a, b, zeroEq, zeroRev, anchorEq, anchorRev, turnRev,
        turnCenter, srcCenter, involutive.injective.eq_iff, sub_right_inj,
        Fiber.comparesDirectly] at dij cij cji ⊢ <;>
      tauto
  let result : ScalarTail L w R :=
    ⟨fun j => (point j).1, fun j => (point j).2.1, fun j => (point j).2.2,
      center, center, anchor,
      fun i j => (sameAxis i j).1.trans (tail.rowEq i j),
      fun i j => (sameAxis i j).2.1.trans (tail.colEq i j),
      fun i j => (sameAxis i j).2.2.trans (tail.symbolEq i j),
      fun j => by cases h : family j <;> simp [point, fiberCoordinates, h]⟩
  exact ⟨result, rfl, rfl, rfl, fiberLaw⟩

/-- The head record can be replaced. Its comparisons with later queries are
irrelevant to the triangular rank certificate. -/
theorem no_productive_eight_of_scalar_tail {R : Type} [CommRing R] [IsDomain R] [Infinite R]
    {n : Nat} {L : Square n} {q : Fin 8 → Query n} {w : Fin 8 → Cell n}
    (productive : Productive L q w) (tail : ScalarTail L w R)
    (law : R → R → R)
    (tailLaw : ∀ j, tail.symbol j = law (tail.row j) (tail.col j))
    (headRow headCol : R)
    (headRowNe : tail.anchorRow ≠ headRow) (headColNe : tail.anchorCol ≠ headCol)
    (headSymNe : tail.anchorSymbol ≠ law headRow headCol)
    (bound : ∀ (a b c x y z : Fin 8 → R), (∀ j, z j = law (x j) (y j)) →
      (∀ i j, i < j → evaluation a b c x y z i j = 0) →
      (∀ i, evaluation a b c x y z i i ≠ 0) → (8 : Nat) ≤ 7) : False := by
  classical
  have rowCodes (i : Fin 7) : ∃ value, ∀ j, value = tail.row j ↔
      (q i.succ).row = some (w j.succ).1 :=
    code_queries (fun j => some (w j.succ).1) tail.row
      (fun u v => by simpa using tail.rowEq u v) (q i.succ).row
  have colCodes (i : Fin 7) : ∃ value, ∀ j, value = tail.col j ↔
      (q i.succ).col = some (w j.succ).2 :=
    code_queries (fun j => some (w j.succ).2) tail.col
      (fun u v => by simpa using tail.colEq u v) (q i.succ).col
  have symCodes (i : Fin 7) : ∃ value, ∀ j, value = tail.symbol j ↔
      (q i.succ).symbol = some (L.entry (w j.succ).1 (w j.succ).2) :=
    code_queries (fun j => some (L.entry (w j.succ).1 (w j.succ).2)) tail.symbol
      (fun u v => by simpa using tail.symbolEq u v) (q i.succ).symbol
  let a : Fin 8 → R := Fin.cases tail.anchorRow (fun i => Classical.choose (rowCodes i))
  let b : Fin 8 → R := Fin.cases tail.anchorCol (fun i => Classical.choose (colCodes i))
  let c : Fin 8 → R := Fin.cases tail.anchorSymbol (fun i => Classical.choose (symCodes i))
  let x : Fin 8 → R := Fin.cases headRow tail.row
  let y : Fin 8 → R := Fin.cases headCol tail.col
  let z : Fin 8 → R := Fin.cases (law headRow headCol) tail.symbol
  have agrees (i j : Fin 7) : evaluation a b c x y z i.succ j.succ ≠ 0 ↔
      accepts L (q i.succ) (w j.succ) := by
    simp [evaluation, a, b, c, x, y, z, accepts, mul_ne_zero_iff, sub_ne_zero,
      Classical.choose_spec (rowCodes i) j, Classical.choose_spec (colCodes i) j,
      Classical.choose_spec (symCodes i) j, and_assoc]
  have relation (j : Fin 8) : z j = law (x j) (y j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact tailLaw i
  have above (i j : Fin 8) (h : i < j) : evaluation a b c x y z i j = 0 := by
    revert h
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j
    · exact (Fin.not_lt_zero i h).elim
    · revert h
      refine Fin.cases (fun _ => ?_) (fun i h => ?_) i
      · rcases tail.hitsAnchor j with hit | hit | hit <;>
          simp [evaluation, a, b, c, x, y, z, hit]
      · exact not_not.mp (fun nonzero => productive.2 _ _ h ((agrees i j).mp nonzero))
  have diag (i : Fin 8) : evaluation a b c x y z i i ≠ 0 := by
    refine Fin.cases ?_ (fun j => (agrees j j).mpr (productive.1 _)) i
    simp [evaluation, a, b, c, x, y, z, mul_ne_zero_iff, sub_ne_zero,
      headRowNe, headColNe, headSymNe]
  exact (by decide : ¬ (8 : Nat) ≤ 7) (bound a b c x y z relation above diag)

theorem no_productive_eight_of_multiplicative_parameters {n : Nat} {L : Square n}
    {w : Fin 8 → Cell n} {q : Fin 8 → Query n}
    {G : Type} [AddCommGroup G] (tail : NormalizedTail L w G) (productive : Productive L q w)
    {R : Type} [Field R] [Infinite R] (family : Fin 7 → Fiber) (param : Fin 7 → G)
    (source : ∀ j, fiberPoint tail.anchor (family j) (param j) =
      (tail.row j, tail.col j, tail.symbol j))
    (anchor : R) (nonzero : anchor ≠ 0) (value : Fin 7 → R)
    (values_nonzero : ∀ j, value j ≠ 0)
    (centerEq : ∀ i, value i = 1 ↔ param i = 0)
    (anchorEq : ∀ i, value i = anchor ↔ param i = tail.anchor)
    (direct : ∀ i j, (family i).comparesDirectly (family j) →
      (value i = value j ↔ param i = param j))
    (cross : ∀ i j, family i = .row → family j = .symbol →
      (value i = anchor / value j ↔ param i = tail.anchor - param j)) : False := by
  let turn (u : R) := anchor / u
  have inv : Function.Involutive turn := by
    intro u
    simp [turn, div_div_eq_mul_div, nonzero]
  have law (j : Fin 7) :
      let p := fiberCoordinates 1 anchor turn (family j) (value j)
      p.2.2 = p.1 * p.2.1 := by
    cases h : family j <;> simp [fiberCoordinates, h, turn, values_nonzero j, mul_div_cancel₀]
  obtain ⟨result, rflRow, rflCol, rflSym, resultLaw⟩ :=
    scalar_tail_of_fiber_parameters tail family param source 1 anchor turn inv (by simp [turn])
      value centerEq anchorEq direct cross (· * ·) law
  exact no_productive_eight_of_scalar_tail productive result (· * ·) resultLaw
    0 0 (by simp [rflRow]) (by simp [rflCol]) (by simpa [rflSym] using nonzero)
    scalar_bound_seven_mul

private theorem no_eight_with_few_full_fixed {n : Nat} {L : Square n}
    {w : Fin 8 → Cell n} {q : Fin 8 → Query n}
    {G : Type} [AddCommGroup G] [DecidableEq G] (tail : NormalizedTail L w G)
    (productive : Productive L q w) (family : Fin 7 → Fiber) (param : Fin 7 → G)
    (source : ∀ j, fiberPoint tail.anchor (family j) (param j) =
      (tail.row j, tail.col j, tail.symbol j))
    (capacity : (fullFixedPoints tail.anchor family param).card ≤ if tail.anchor = 0 then 1 else 2) :
    False := by
  let distinct : Bool := decide (tail.anchor ≠ 0)
  obtain ⟨code, valid, centers, anchors, direct, cross⟩ :=
    multiplicative_orbit_codes tail.anchor family param capacity
  let value (i : Fin 7) := (code i).scalar distinct
  have scalarEq {a b : OrbitCode} (ha : a.valid distinct) (hb : b.valid distinct) :
      a.scalar distinct = b.scalar distinct ↔ a = b :=
    ⟨OrbitCode.scalar_injective ha hb, congrArg (OrbitCode.scalar distinct)⟩
  have nonzero : rationalAnchor distinct ≠ 0 := by cases distinct <;> norm_num [rationalAnchor]
  refine no_productive_eight_of_multiplicative_parameters tail productive family param source
    (rationalAnchor distinct) nonzero value (fun i => OrbitCode.scalar_nonzero _ _) ?_ ?_ ?_ ?_
  · intro i
    change (code i).scalar distinct = (OrbitCode.anchor false).scalar distinct ↔ param i = 0
    exact (scalarEq (valid i) (by simp [OrbitCode.valid])).trans (centers i)
  · intro i
    have eq : (OrbitCode.anchor distinct).scalar distinct = rationalAnchor distinct := by
      cases distinct <;> rfl
    rw [← eq]
    exact (scalarEq (valid i) (by simp [OrbitCode.valid])).trans (anchors i)
  · intro i j h
    exact (scalarEq (valid i) (valid j)).trans (direct i j h)
  · intro i j hi hj
    rw [show rationalAnchor distinct / value j = ((code j).turn distinct).scalar distinct from
      (OrbitCode.scalar_turn (valid j)).symm]
    exact (scalarEq (valid i) (OrbitCode.turn_valid (valid j))).trans (cross i j hi hj)

private theorem no_eight_with_two_full_fixed_at_zero {n : Nat} {L : Square n}
    {w : Fin 8 → Cell n} {q : Fin 8 → Query n}
    {G : Type} [AddCommGroup G] [DecidableEq G] (tail : NormalizedTail L w G)
    (productive : Productive L q w) (family : Fin 7 → Fiber) (param : Fin 7 → G)
    (source : ∀ j, fiberPoint tail.anchor (family j) (param j) =
      (tail.row j, tail.col j, tail.symbol j))
    (anchorZero : tail.anchor = 0)
    (many : 2 ≤ (fullFixedPoints tail.anchor family param).card) : False := by
  classical
  let fixed := fullFixedPoints tail.anchor family param
  let inside := Finset.univ.filter fun i => param i ∈ fixed
  let outside := Finset.univ \ inside
  have memFixed (u : G) (h : u ∈ fixed) :=
    (mem_fullFixedPoints tail.anchor family param u).mp h
  have six := tail.three_times_full_fixed_le fixed inside
    (fun u h => ⟨(memFixed u h).1, (memFixed u h).2.1, (memFixed u h).2.2.1⟩)
    (fun u h f => by
      obtain ⟨i, hi, hf⟩ := (memFixed u h).2.2.2 f
      exact ⟨⟨i, by simp [inside, hi, h]⟩, by simpa [hf, hi] using source i⟩)
  have partition : outside.card + inside.card = 7 := by
    simpa [outside] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ inside)
  have outsideBound : outside.card ≤ 1 := by
    change 2 ≤ fixed.card at many
    omega
  have allowed (i j : Fin 7) (hi : family i = .row) (hj : family j = .symbol) :
      param i = param j ↔ param i = tail.anchor - param j := by
    have different : i ≠ j := fun eq => Fiber.noConfusion (hi.symm.trans (eq ▸ hj))
    have oneInside : param i ∈ fixed ∨ param j ∈ fixed := by
      by_contra h
      push Not at h
      exact different (Finset.card_le_one.mp outsideBound i (by simp [outside, inside, h.1])
        j (by simp [outside, inside, h.2]))
    rcases oneInside with hi' | hj'
    · have hfix := (memFixed _ hi').2.2.1
      constructor
      · intro eq
        rw [← eq, hfix]
      · intro eq
        have h₁ := congrArg (fun v => tail.anchor - v) eq
        rw [hfix, sub_sub_cancel] at h₁
        exact h₁
    · rw [(memFixed _ hj').2.2.1]
  obtain ⟨key, keyEq⟩ := finite_label_codes param
  let R := Polynomial (ZMod 2)
  let value (j : Fin 7) : R := if param j = 0 then 0 else Polynomial.X ^ (key j + 1)
  have valueZero (i : Fin 7) : value i = 0 ↔ param i = 0 := by
    by_cases h : param i = 0
    · simp [value, h]
    · exact iff_of_false (by simpa only [value, ite_eq_right h] using
        (pow_ne_zero (key i + 1) (Polynomial.X_ne_zero : (Polynomial.X : R) ≠ 0))) h
  have valuesEq (i j : Fin 7) : value i = value j ↔ param i = param j := by
    constructor
    · intro h
      by_cases hi : param i = 0
      · exact hi.trans ((valueZero j).mp (h.symm.trans ((valueZero i).mpr hi))).symm
      · have hj : param j ≠ 0 := fun hj => hi ((valueZero i).mp (h.trans ((valueZero j).mpr hj)))
        have d := congrArg Polynomial.natDegree h
        simp only [value, ite_eq_right hi, ite_eq_right hj, Polynomial.natDegree_X_pow,
          Nat.add_right_cancel_iff] at d
        exact (keyEq i j).mp d
    · intro eq
      simp [value, eq, (keyEq i j).mpr eq]
  have doubled (v : R) : v + v = 0 := by
    have two : (2 : R) = 0 := by
      rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 from by decide, map_zero]
    rw [← two_mul, two, zero_mul]
  have law (j : Fin 7) :
      let p := fiberCoordinates 0 0 id (family j) (value j)
      p.2.2 = p.1 + p.2.1 := by
    cases h : family j <;> simp [fiberCoordinates, h, doubled]
  obtain ⟨result, rowAnchor, colAnchor, symAnchor, law⟩ :=
    scalar_tail_of_fiber_parameters tail family param source (0 : R) 0 id
      (fun _ => rfl) rfl value valueZero (by simpa [anchorZero] using valueZero)
      (fun i j _ => valuesEq i j)
      (fun i j hi hj => (valuesEq i j).trans (allowed i j hi hj)) (· + ·) law
  have outsideTwo : ∃ h : R, h ≠ 0 ∧ h ≠ -1 := by
    obtain ⟨h, hh⟩ := (Set.toFinite ({0, -1} : Set R)).exists_notMem
    exact ⟨h, by simpa using hh⟩
  obtain ⟨head, neZero, neNeg⟩ := outsideTwo
  have sumNe : (0 : R) ≠ 1 + head := by
    intro h
    exact neNeg (by rwa [eq_comm, add_comm, add_eq_zero_iff_eq_neg] at h)
  exact no_productive_eight_of_scalar_tail productive result (· + ·) law
    1 head (by simp [rowAnchor]) (by simpa only [colAnchor] using Ne.symm neZero)
    (by simpa only [symAnchor] using sumNe) scalar_bound_seven_add

theorem abelian_excludes_eight {n : Nat} {L : Square n}
    (iso : AbelianIsotope L) : ¬ Attainable L 8 := by
  classical
  rintro ⟨q, w, productive⟩
  obtain ⟨G, group, ⟨tail⟩⟩ := normalized_tail_of_abelian iso productive
  have existsFiber (j : Fin 7) := tail.in_fiber j
  let family (j : Fin 7) := Classical.choose (existsFiber j)
  let param (j : Fin 7) := Classical.choose (Classical.choose_spec (existsFiber j))
  have source (j : Fin 7) : fiberPoint tail.anchor (family j) (param j) =
      (tail.row j, tail.col j, tail.symbol j) :=
    Classical.choose_spec (Classical.choose_spec (existsFiber j))
  let fixed := fullFixedPoints tail.anchor family param
  have memFixed (u : G) (h : u ∈ fixed) :=
    (mem_fullFixedPoints tail.anchor family param u).mp h
  have bound := tail.three_times_full_fixed_le fixed Finset.univ
    (fun u h => ⟨(memFixed u h).1, (memFixed u h).2.1, (memFixed u h).2.2.1⟩)
    (fun u h f => by
      obtain ⟨i, hi, hf⟩ := (memFixed u h).2.2.2 f
      exact ⟨⟨i, Finset.mem_univ i⟩, by simpa [hf, hi] using source i⟩)
  simp only [Finset.card_fin] at bound
  by_cases zero : tail.anchor = 0
  · by_cases few : fixed.card ≤ 1
    · exact no_eight_with_few_full_fixed tail productive family param source (by simpa [zero, fixed] using few)
    · exact no_eight_with_two_full_fixed_at_zero tail productive family param source zero (by
        change 2 ≤ fixed.card
        omega)
  · apply no_eight_with_few_full_fixed tail productive family param source
    rw [ite_eq_right zero]
    change fixed.card ≤ 2
    omega

theorem nonabelian_exact_capacity {n : Nat} (hn : 3 ≤ n) (L : Square n)
    (notAbelian : ¬ AbelianIsotope L) : ExactCapacity L 8 :=
  ⟨attainable_eight_of_not_abelianIsotope hn L notAbelian,
    fun _ h => attainable_le_eight h⟩

theorem attainable_prefix {n k j : Nat} {L : Square n} (h : Attainable L k) (le : j ≤ k) :
    Attainable L j := by
  obtain ⟨menu, records, own, prior⟩ := h
  let prefixIndex (i : Fin j) : Fin k := ⟨i.val, i.isLt.trans_le le⟩
  exact ⟨fun i => menu (prefixIndex i), fun i => records (prefixIndex i), fun i => own _,
    fun i l hlt => prior (prefixIndex i) (prefixIndex l) hlt⟩

theorem statement_iff_abelian_excludes_eight :
    statement ↔ ∀ (n : Nat) (L : Square n), 3 ≤ n → AbelianIsotope L → ¬ Attainable L 8 := by
  constructor
  · intro full n L hn iso eight
    have impossible := ((full n L hn).1 iso).2 8 eight
    omega
  · intro excludes n L hn
    refine ⟨fun iso => ⟨attainable_seven hn L, ?_⟩, nonabelian_exact_capacity hn L⟩
    intro k h
    by_contra larger
    exact excludes n L hn iso (attainable_prefix h (by omega))

end LatinSpec

theorem latinCapacity : LatinSpec.statement :=
  LatinSpec.statement_iff_abelian_excludes_eight.mpr (fun _ _ _ iso =>
    LatinSpec.abelian_excludes_eight iso)

#print axioms latinCapacity
#print axioms LatinSpec.attainable_seven_of_identity
#print axioms LatinSpec.attainable_seven
#print axioms LatinSpec.attainable_eight_of_noncommuting_identity
#print axioms LatinSpec.attainable_eight_of_not_abelianIsotope
#print axioms LatinSpec.scalar_bound_seven_mul
#print axioms LatinSpec.scalar_bound_seven_add
#print axioms LatinSpec.attainable_le_eight
#print axioms LatinSpec.exact_capacity_of_scalar_mul
#print axioms LatinSpec.exact_capacity_of_scalar_add
#print axioms LatinSpec.exact_capacity_of_additive_labels
#print axioms LatinSpec.exact_capacity_of_cyclic_isotope
#print axioms LatinSpec.no_productive_eight_of_scalar_tail
#print axioms LatinSpec.normalized_tail_of_abelian
#print axioms LatinSpec.NormalizedTail.three_times_full_fixed_le
#print axioms LatinSpec.scalar_tail_of_fiber_parameters
#print axioms LatinSpec.no_productive_eight_of_multiplicative_parameters
#print axioms LatinSpec.orbit_sides
#print axioms LatinSpec.sides_for_incomplete_fixed
#print axioms LatinSpec.rationalPair_eq
#print axioms LatinSpec.OrbitCode.scalar_injective
#print axioms LatinSpec.nonabelian_exact_capacity
#print axioms LatinSpec.statement_iff_abelian_excludes_eight
