import SparseInverseRules

open scoped BigOperators

namespace SparseInverse
namespace LocalRules

variable {n m : ℕ}

noncomputable def signedRows (A : LocalRules n m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => A.Good i ∧ SignedProjection (A.eval i))

noncomputable def smallRows (A : LocalRules n m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => A.Good i ∧ ¬ SignedProjection (A.eval i))

noncomputable def badRows (A : LocalRules n m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => A.Bad i)

@[simp] theorem mem_signedRows (A : LocalRules n m) (i : Fin n) :
    i ∈ A.signedRows ↔ A.Good i ∧ SignedProjection (A.eval i) := by
  classical
  simp [signedRows]

@[simp] theorem mem_smallRows (A : LocalRules n m) (i : Fin n) :
    i ∈ A.smallRows ↔ A.Good i ∧ ¬ SignedProjection (A.eval i) := by
  classical
  simp [smallRows]

@[simp] theorem mem_badRows (A : LocalRules n m) (i : Fin n) :
    i ∈ A.badRows ↔ A.Bad i := by
  classical
  simp [badRows]

theorem partition_card (A : LocalRules n m) :
    A.signedRows.card + A.smallRows.card + A.badRows.card = n := by
  classical
  let G := Finset.univ.filter A.Good
  have hs : G.filter (fun i => SignedProjection (A.eval i)) = A.signedRows := by
    ext i
    simp [G]
  have ht : G.filter (fun i => ¬ SignedProjection (A.eval i)) = A.smallRows := by
    ext i
    simp [G]
  have hh := Finset.card_filter_add_card_filter_not (s := G)
    (p := fun i => SignedProjection (A.eval i))
  rw [hs, ht] at hh
  rw [hh]
  have hb : Finset.univ.filter (fun i => ¬ A.Good i) = A.badRows := by
    ext i
    simp [Bad]
  rw [← hb]
  exact (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := A.Good)).trans (by simp)

theorem good_row_image {D : Finset (Word n)} {b : Domain D → Word m} (A : LocalRules n m)
    (h : A.Decodes b) (i : Fin n) (hi : i ∈ A.smallRows) :
    (D.image (fun x => x i)).card ≤ 3 := by
  classical
  obtain ⟨hg, hn⟩ := (mem_smallRows A i).mp hi
  have hcard := (scalar_classification (A.eval i) ((good_iff_eval A i).mp hg)).resolve_left hn
  refine (Finset.card_le_card (t := Finset.univ.image (A.eval i)) ?_).trans hcard
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨b ⟨x, hx⟩, Finset.mem_univ _, h ⟨x, hx⟩ i⟩

structure Count {D : Finset (Word n)} (A : LocalRules n m) (b : Domain D → Word m) where
  k : ℕ
  matching : SignedMatch b k
  matched_support : ∀ j, matching.output j ∈ A.support (matching.source j)
  matched_good : ∀ j, matching.source j ∈ A.signedRows
  k_le_signed : k ≤ A.signedRows.card
  bound : D.card ≤ 5^k * 5^A.badRows.card * 3^A.smallRows.card

/-- Charge one free bin label per distinct signed projection coordinate. Each
of the other good rows contributes at most three possible source labels. -/
theorem count_distinct_projections {D : Finset (Word n)} {b : Domain D → Word m}
    (A : LocalRules n m) (h : A.Decodes b) : Nonempty (Count A b) := by
  classical
  let P := A.signedRows
  let B := A.badRows
  let S := A.smallRows
  have hex (i : ↑P) := ((mem_signedRows A i.val).mp i.property).2
  choose col c e he hf using hex
  let U := (Finset.univ : Finset ↑P).image col
  let k := U.card
  have hdec (x : Domain D) (i : ↑P) :=
    (h x i.val).symm.trans (hf i (b x))
  have hex' (j : ↑U) : ∃ i : ↑P, col i = j.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
    exact ⟨i, hi⟩
  choose row hrow using hex'
  let enum : Fin k ≃ ↑U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  have hrow_inj : Function.Injective row := by
    intro x y heq
    exact Subtype.ext ((hrow x).symm.trans ((congrArg col heq).trans (hrow y)))
  let M : SignedMatch b k :=
    { source := ⟨fun j => (row (enum j)).val,
        Subtype.val_injective.comp (hrow_inj.comp enum.injective)⟩
      output := ⟨fun j => (enum j).val, Subtype.val_injective.comp enum.injective⟩
      constant := fun j => c (row (enum j))
      sign := fun j => e (row (enum j))
      sign_unit := fun j => he (row (enum j))
      equation := fun x j => by
        change x.val (row (enum j)).val =
          c (row (enum j)) + (e (row (enum j)) : ZMod 5) * b x (enum j).val
        rw [← hrow]
        exact hdec x (row (enum j)) }
  refine ⟨⟨k, M, ?_, fun j => (row (enum j)).property, ?_, ?_⟩⟩
  · intro j
    change (enum j).val ∈ A.support (row (enum j)).val
    rw [← hrow]
    exact projection_in_support A _ _ _ _ (he _) (hf _)
  · change U.card ≤ P.card
    exact Finset.card_image_le.trans_eq (by simp)
  let labels (i : ↑S) := D.image (fun x => x i.val)
  let enc (x : Domain D) : (↑U → ZMod 5) × (↑B → ZMod 5) × ((i : ↑S) → ↑(labels i)) :=
    (fun j => b x j.val, fun i => x.val i.val,
      fun i => ⟨x.val i.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩)
  have hinj : Function.Injective enc := by
    intro x y heq
    apply Subtype.ext
    funext i
    by_cases hg : A.Good i
    · by_cases hp : SignedProjection (A.eval i)
      · let j : ↑P := ⟨i, (mem_signedRows A i).mpr ⟨hg, hp⟩⟩
        let u : ↑U := ⟨col j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        have hb : b x (col j) = b y (col j) := congrFun (congrArg Prod.fst heq) u
        change x.val j.val = y.val j.val
        rw [hdec x j, hdec y j, hb]
      · let j : ↑S := ⟨i, (mem_smallRows A i).mpr ⟨hg, hp⟩⟩
        exact congrArg Subtype.val (congrFun (congrArg (fun v => v.2.2) heq) j)
    · let j : ↑B := ⟨i, (mem_badRows A i).mpr hg⟩
      exact congrFun (congrArg (fun v => v.2.1) heq) j
  have henc : D.card ≤ 5^k * (5^B.card * ∏ i : ↑S, (labels i).card) := by
    simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, ZMod.card,
      Finset.prod_const, Finset.card_univ, k] using Fintype.card_le_of_injective enc hinj
  have hlabels : (∏ i : ↑S, (labels i).card) ≤ 3^S.card := by
    calc
      _ ≤ ∏ _ : ↑S, 3 := Finset.prod_le_prod fun i _ => good_row_image A h _ i.property
      _ = _ := by simp
  simpa only [Nat.mul_assoc] using henc.trans
    (Nat.mul_le_mul_left (5^k) (Nat.mul_le_mul_left (5^B.card) hlabels))

theorem Count.coarse_bound {D : Finset (Word n)} {A : LocalRules n m} {b : Domain D → Word m}
    (C : Count A b) :
    D.card ≤ 5^(C.k + A.badRows.card) * 3^(n - C.k - A.badRows.card) := by
  have hs := partition_card A
  have hk := C.k_le_signed
  have hc : A.smallRows.card ≤ n - C.k - A.badRows.card := by omega
  rw [pow_add]
  exact C.bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hc))

theorem Count.dilation {D : Finset (Word n)} {A : LocalRules n m} {b : Domain D → Word m}
    (C : Count A b) {offset : Domain D → Fin m → ℝ} (h : Preserves b offset) :
    D.card * 2^(m-C.k) ≤ 5^(n-C.k) * (4^C.k * 5^(m-C.k)) :=
  aligned_dilation h C.matching.toAligned

end LocalRules
end SparseInverse
