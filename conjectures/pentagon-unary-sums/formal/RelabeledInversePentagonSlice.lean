import RelabeledInversePentagonPivot
import SparseInverseSpec

open scoped BigOperators

namespace RelabeledInverse

open ArbitraryAffine (Word Domain)
open ArbitraryAffineMatrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem constant_of_cycle (f : ZMod 5 → ZMod 5)
    (h : ∀ z, f (z+1) = f z) (x y : ZMod 5) : f x = f y := by
  have hz (d : ℕ) : f (d : ZMod 5) = f 0 := by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.cast_succ, h, ih]
  exact ((ZMod.natCast_zmod_val x) ▸ hz x.val).trans
    ((ZMod.natCast_zmod_val y) ▸ hz y.val).symm

private theorem clearedDecoder {n m k : ℕ} (a : Word 5 n) (g : UnaryTerms 5 n m)
    (s z : Word 5 m) (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m) (i : Fin n) :
    unaryDecoder a g z i - ∑ l, coeff (chordMatrix g s) r c i l * unaryDecoder a g z (r l) =
      (a i - ∑ l, coeff (chordMatrix g s) r c i l * a (r l)) +
        ∑ j, clearedTerm g s r c i j (z j) := by
  simp only [unaryDecoder, Pi.add_apply, Finset.sum_apply, clearedTerm, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (l : Fin k) (j : Fin m) => coeff (chordMatrix g s) r c i l * g j (z j) (r l))]
  abel

private theorem large_fiber {X Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (D : Finset X) (f : X → Y) :
    ∃ z : Y, D.card ≤ Fintype.card Y * (D.filter (fun x => f x = z)).card := by
  classical
  let E (z : Y) := D.filter (fun x => f x = z)
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (fun z => (E z).card)
    Finset.univ_nonempty
  refine ⟨z, ?_⟩
  calc
    D.card = ∑ z : Y, (E z).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : Y, (E z).card := Finset.sum_le_sum hz
    _ = _ := by simp [E]

/-- Keep all native coordinates and exactly the nonpivot physical coordinates.
The projected chart uses the same labels and offsets on those axes. -/
theorem pentagon_locality_one_slice {n m k : ℕ} {D : Finset (Word 5 n)}
    (b : Domain D → Word 5 m) (o : Domain D → Fin m → ℝ)
    (a : Word 5 n) (g : UnaryTerms 5 n m) (hdec : ∀ x, unaryDecoder a g (b x) = x.val)
    (hp : QuadraticInverse.Preserves 2 b o) (s : Word 5 m)
    (P : MinorPair (chordMatrix g s) k) (hmax : IsMaximalChordPair g k) :
    ∃ (E : Finset (Word 5 n)) (hED : E ⊆ D) (e : Fin (m-2*k) ↪ Fin m),
      2*k ≤ m ∧ (∀ j, j ∈ Set.range e ↔ P.Outside j) ∧ D.card ≤ E.card * 5^(3*k) ∧
      (∃ (native : Word 5 k) (physical : (Fin k ⊕ Fin k) → ZMod 5),
        ∀ x : Domain E, (∀ i, x.val (P.rows i) = native i) ∧
          (∀ j, b ⟨x.val, hED x.property⟩ (P.columns j) = physical j)) ∧
      let b' (x : Domain E) (j : Fin (m-2*k)) := b ⟨x.val, hED x.property⟩ (e j)
      let o' (x : Domain E) (j : Fin (m-2*k)) := o ⟨x.val, hED x.property⟩ (e j)
      Function.Injective b' ∧ SparseInverse.LocallyDetermined 1 b' ∧ SparseInverse.Preserves b' o' := by
  classical
  let bins (x : Word 5 n) : Word 5 m := if hx : x ∈ D then b ⟨x,hx⟩ else 0
  let key (x : Word 5 n) : Word 5 k × ((Fin k ⊕ Fin k) → ZMod 5) :=
    (fun i => x (P.rows i), fun j => bins x (P.columns j))
  obtain ⟨z, hz⟩ := large_fiber D key
  let E := D.filter (fun x => key x = z)
  have hED : E ⊆ D := Finset.filter_subset _ _
  let incl (x : Domain E) : Domain D := ⟨x.val, hED x.property⟩
  have hkey (x y : Domain E) : key x.val = key y.val :=
    (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm
  have hnative (x y : Domain E) (i : Fin k) : x.val (P.rows i) = y.val (P.rows i) :=
    congrFun (congrArg Prod.fst (hkey x y)) i
  have hbins (x y : Domain E) (j : Fin m) (hj : ¬ P.Outside j) :
      b (incl x) j = b (incl y) j := by
    have hm : j ∈ Set.range P.columns := by
      by_contra hn
      exact hj ((P.outside_iff j).mpr hn)
    obtain ⟨l, rfl⟩ := hm
    have h := congrFun (congrArg Prod.snd (hkey x y)) l
    simpa [key, bins, incl, hED x.property, hED y.property] using h
  have hcard : D.card ≤ E.card * 5^(3*k) := by
    have hsize : Fintype.card (Word 5 k × ((Fin k ⊕ Fin k) → ZMod 5)) = 5^(3*k) := by
      simp [ZMod.card, ← pow_add, show k + (k+k) = 3*k by omega]
    simpa only [hsize, Nat.mul_comm] using hz
  let J := (Set.range P.columns)ᶜ
  have hw : 2*k ≤ m := by
    simpa [two_mul] using Fintype.card_le_of_injective P.columns P.columns.injective
  have hJ : Fintype.card J = m-2*k := by
    change Fintype.card ((Set.range P.columns)ᶜ : Set (Fin m)) = _
    rw [Fintype.card_compl_set, Fintype.card_range P.columns]
    simp [two_mul]
  let iso : Fin (m-2*k) ≃ J := (Fintype.equivFinOfCardEq hJ).symm
  let e : Fin (m-2*k) ↪ Fin m := iso.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange (j : Fin m) : j ∈ Set.range e ↔ P.Outside j := by
    rw [P.outside_iff]
    constructor
    · rintro ⟨l, rfl⟩
      exact (iso l).property
    · intro hj
      refine ⟨iso.symm ⟨j, hj⟩, ?_⟩
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨j, hj⟩)
  let b' (x : Domain E) (j : Fin (m-2*k)) := b (incl x) (e j)
  let o' (x : Domain E) (j : Fin (m-2*k)) := o (incl x) (e j)
  have hlocal : SparseInverse.LocallyDetermined 1 b' := by
    intro i
    by_cases hi : i ∈ Set.range P.rows
    · obtain ⟨l, rfl⟩ := hi
      exact ⟨∅, by simp, fun x y _ => hnative x y l⟩
    · obtain ⟨c, _, hc⟩ := maximal_chord_residual_choice g s P hmax i hi
      let active (j : Fin m) := ∃ z, clearedTerm g s P.rows c i j (z+1) ≠
        clearedTerm g s P.rows c i j z
      let A := Finset.univ.filter fun l : Fin (m-2*k) => active (e l)
      have outside (l : Fin (m-2*k)) : P.Outside (e l) := (hrange _).mp ⟨l,rfl⟩
      refine ⟨A, Finset.card_le_one.mpr (fun l hl v hv => e.injective
        (hc _ _ (outside l) (outside v) (Finset.mem_filter.mp hl).2
          (Finset.mem_filter.mp hv).2)), ?_⟩
      intro x y he
      have hterms (j : Fin m) :
          clearedTerm g s P.rows c i j (b (incl x) j) =
            clearedTerm g s P.rows c i j (b (incl y) j) := by
        by_cases hj : P.Outside j
        · obtain ⟨l, rfl⟩ := (hrange j).mpr hj
          by_cases ha : active (e l)
          · exact congrArg _ (he l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
          · exact constant_of_cycle _ (fun z => by_contra fun hn => ha ⟨z,hn⟩) _ _
        · rw [hbins x y j hj]
      have eqx := clearedDecoder a g s (b (incl x)) P.rows c i
      have eqy := clearedDecoder a g s (b (incl y)) P.rows c i
      rw [hdec (incl x)] at eqx
      rw [hdec (incl y)] at eqy
      change x.val i - _ = _ at eqx
      change y.val i - _ = _ at eqy
      rw [Finset.sum_congr rfl (fun j _ => hterms j)] at eqx
      have hn : (∑ l, coeff (chordMatrix g s) P.rows c i l * x.val (P.rows l)) =
          ∑ l, coeff (chordMatrix g s) P.rows c i l * y.val (P.rows l) :=
        Finset.sum_congr rfl (fun l _ => congrArg _ (hnative x y l))
      rw [hn] at eqx
      exact sub_left_inj.mp (eqx.trans eqy.symm)
  refine ⟨E, hED, e, hw, hrange, hcard, ?_, ?_, hlocal, ?_⟩
  · refine ⟨z.1, z.2, fun x => ?_⟩
    have hx := (Finset.mem_filter.mp x.property).2
    refine ⟨fun i => congrFun (congrArg Prod.fst hx) i, fun j => ?_⟩
    simpa [key, bins, hED x.property] using congrFun (congrArg Prod.snd hx) j
  · intro x y he
    apply Subtype.ext
    funext i
    obtain ⟨A, _, hA⟩ := hlocal i
    exact hA x y (fun j _ => congrFun he j)
  · refine ⟨fun x j => hp.1 (incl x) (e j), ?_⟩
    intro x y hxy
    obtain ⟨j, hj⟩ := hp.2 (incl x) (incl y) hxy
    have hout : P.Outside j := by
      by_contra hn
      have hb := hbins x y j hn
      have hx := hp.1 (incl x) j
      have hy := hp.1 (incl y) j
      have hl := hj.1
      unfold QuadraticInverse.position at hl
      rw [hb] at hl
      have hlt :
          |((b (incl y) j).val : ℝ) / 5 + o (incl x) j -
            (((b (incl y) j).val : ℝ) / 5 + o (incl y) j)| < 2 / (5 : ℝ) := by
        apply abs_sub_lt_iff.mpr
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      exact (not_lt_of_ge hlt.le) hl
    obtain ⟨l, rfl⟩ := (hrange j).mpr hout
    exact ⟨l, hj⟩

end RelabeledInverse

#print axioms RelabeledInverse.pentagon_locality_one_slice
