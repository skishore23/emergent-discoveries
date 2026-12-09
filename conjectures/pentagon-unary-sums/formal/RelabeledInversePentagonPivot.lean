import RelabeledInversePentagonSpec
import MaximalMinors

open scoped BigOperators

namespace RelabeledInverse

open ArbitraryAffine (Word Domain)
open ArbitraryAffineMatrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- No physical start admits an extension to size `k+1`. -/
def IsMaximalChordPair {n m : ℕ} (g : UnaryTerms 5 n m) (k : ℕ) : Prop :=
  ∀ t, ¬ HasCommonChordMinors g t (k+1)

theorem hasCommonChordMinors_iff_minorPair {n m k : ℕ} (g : UnaryTerms 5 n m)
    (s : Word 5 m) : HasCommonChordMinors g s k ↔ Nonempty (MinorPair (chordMatrix g s) k) := by
  constructor
  · rintro ⟨r, l, c, hd, hl, hc⟩
    exact ⟨⟨r, l, c, fun a b h => Set.disjoint_left.mp hd ⟨a,h⟩ ⟨b,rfl⟩, hl, hc⟩⟩
  · rintro ⟨P⟩
    refine ⟨P.rows, P.left, P.right, Set.disjoint_left.mpr ?_, P.left_unit, P.right_unit⟩
    rintro _ ⟨a, ha⟩ ⟨b, hb⟩
    exact P.disjoint a b (ha.trans hb.symm)

theorem exists_maximal_chord_pair {n m : ℕ} (g : UnaryTerms 5 n m) :
    ∃ (k : ℕ) (s : Word 5 m), HasCommonChordMinors g s k ∧ IsMaximalChordPair g k := by
  classical
  let good (k : ℕ) := ∃ s, HasCommonChordMinors g s k
  let _ : DecidablePred good := Classical.decPred _
  have hzero : good 0 := by
    let r : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
    let c : Fin 0 ↪ Fin m := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
    refine ⟨0, r, c, c, Set.disjoint_left.mpr ?_, by simp, by simp⟩
    rintro j ⟨a, _⟩
    exact Fin.elim0 a
  let k := Nat.findGreatest good n
  obtain ⟨s, hs⟩ := Nat.findGreatest_spec (Nat.zero_le n) hzero
  refine ⟨k, s, hs, fun t ht => ?_⟩
  obtain ⟨r, _, _, _, _, _⟩ := show HasCommonChordMinors g t (k+1) from ht
  have hb : k+1 ≤ n := by simpa using Fintype.card_le_of_injective r r.injective
  have hh : k+1 ≤ k := Nat.le_findGreatest hb (show good (k+1) from ⟨t, ht⟩)
  omega

/-- A cleared unary summand with coefficients computed at the original start. -/
noncomputable def clearedTerm {n m k : ℕ} (g : UnaryTerms 5 n m) (s : Word 5 m)
    (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m) (i : Fin n) (j : Fin m) (z : ZMod 5) :
    ZMod 5 :=
  g j z i - ∑ a, coeff (chordMatrix g s) r c i a * g j z (r a)

private theorem coeff_eq_of_columns {n m k : ℕ} {T U : Matrix (Fin n) (Fin m) (ZMod 5)}
    (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m) (i : Fin n)
    (h : ∀ w a, T w (c a) = U w (c a)) : coeff T r c i = coeff U r c i := by
  have hsub : T.submatrix r c = U.submatrix r c := by
    ext a b
    exact h (r a) b
  funext a
  simp only [coeff, Matrix.mul_apply, hsub]
  exact Finset.sum_congr rfl (fun b _ => congrArg (fun z => z * (U.submatrix r c)⁻¹ b a) (h i b))

private theorem residual_eq_chord {n m k : ℕ} (g : UnaryTerms 5 n m) (s t : Word 5 m)
    (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m) (i : Fin n) (j : Fin m)
    (h : ∀ a, t (c a) = s (c a)) :
    ArbitraryAffineMatrix.residual (chordMatrix g t) r c i j =
      clearedTerm g s r c i j (t j + 1) - clearedTerm g s r c i j (t j) := by
  have hc := coeff_eq_of_columns r c i (T := chordMatrix g t) (U := chordMatrix g s)
    (fun w a => by simp only [chordMatrix, h a])
  simp only [ArbitraryAffineMatrix.residual, hc, clearedTerm, chordMatrix, mul_sub, Finset.sum_sub_distrib]
  abel

/-- One clearing has all its nonzero adjacent chords confined to at most one
nonpivot bin, uniformly over all five physical labels of each bin. -/
theorem maximal_chord_residual_choice {n m k : ℕ}
    (g : UnaryTerms 5 n m) (s : Word 5 m) (P : MinorPair (chordMatrix g s) k)
    (hmax : IsMaximalChordPair g k) (i : Fin n) (hi : i ∉ Set.range P.rows) :
    ∃ c : Fin k ↪ Fin m, (c = P.left ∨ c = P.right) ∧
      ∀ u v, P.Outside u → P.Outside v →
        (∃ x, clearedTerm g s P.rows c i u (x+1) ≠ clearedTerm g s P.rows c i u x) →
        (∃ y, clearedTerm g s P.rows c i v (y+1) ≠ clearedTerm g s P.rows c i v y) →
        u = v := by
  classical
  let active (c : Fin k ↪ Fin m) (j : Fin m) :=
    ∃ x, clearedTerm g s P.rows c i j (x+1) ≠ clearedTerm g s P.rows c i j x
  have same (u v : Fin m) (hu : P.Outside u) (hv : P.Outside v)
      (hl : active P.left u) (hr : active P.right v) : u = v := by
    by_contra huv
    obtain ⟨x, hx⟩ := hl
    obtain ⟨y, hy⟩ := hr
    let t (j : Fin m) := if j = u then x else if j = v then y else s j
    have fixed (j : Fin m) (hj : ¬ P.Outside j) : t j = s j := by
      have hju : j ≠ u := fun h => hj (h.symm ▸ hu)
      have hjv : j ≠ v := fun h => hj (h.symm ▸ hv)
      simp [t, hju, hjv]
    have fl (a : Fin k) : t (P.left a) = s (P.left a) :=
      fixed _ (fun h => h.1 ⟨a, rfl⟩)
    have fr (a : Fin k) : t (P.right a) = s (P.right a) :=
      fixed _ (fun h => h.2 ⟨a, rfl⟩)
    have unit (c : Fin k ↪ Fin m) (hc : ∀ a, t (c a) = s (c a))
        (hd : IsUnit ((chordMatrix g s).submatrix P.rows c).det) :
        IsUnit ((chordMatrix g t).submatrix P.rows c).det := by
      have he : (chordMatrix g t).submatrix P.rows c =
          (chordMatrix g s).submatrix P.rows c := by
        ext a b
        simp only [Matrix.submatrix_apply, chordMatrix, hc b]
      rwa [he]
    have leftNonzero : ArbitraryAffineMatrix.residual (chordMatrix g t) P.rows P.left i u ≠ 0 := by
      rw [residual_eq_chord g s t _ _ _ _ fl]
      simpa [t, sub_ne_zero] using hx
    have rightNonzero : ArbitraryAffineMatrix.residual (chordMatrix g t) P.rows P.right i v ≠ 0 := by
      rw [residual_eq_chord g s t _ _ _ _ fr]
      simpa [t, Ne.symm huv, sub_ne_zero] using hy
    apply hmax t
    refine ⟨Fin.Embedding.snoc P.rows hi, Fin.Embedding.snoc P.left hu.1,
      Fin.Embedding.snoc P.right hv.2, Set.disjoint_left.mpr ?_,
      pivot_extension _ _ _ (unit _ fl P.left_unit) _ _ hi hu.1 leftNonzero,
      pivot_extension _ _ _ (unit _ fr P.right_unit) _ _ hi hv.2 rightNonzero⟩
    rintro _ ⟨a, ha⟩ ⟨b, hb⟩
    have hab := ha.trans hb.symm
    revert hab
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · simpa using huv
      · simpa using fun h => hu.2 ⟨b,h.symm⟩
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · simpa using fun h => hv.1 ⟨a,h⟩
      · simpa using P.disjoint a b
  by_cases hr : ∃ v, P.Outside v ∧ active P.right v
  · obtain ⟨v, hv, h⟩ := hr
    exact ⟨P.left, Or.inl rfl, fun u w hu hw h₁ h₂ =>
      (same u v hu hv h₁ h).trans (same w v hw hv h₂ h).symm⟩
  · exact ⟨P.right, Or.inr rfl, fun u _ hu _ h _ => (hr ⟨u, hu, h⟩).elim⟩

end RelabeledInverse

#print axioms RelabeledInverse.exists_maximal_chord_pair
#print axioms RelabeledInverse.hasCommonChordMinors_iff_minorPair
#print axioms RelabeledInverse.maximal_chord_residual_choice
