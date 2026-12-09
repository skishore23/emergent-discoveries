import CommonRowThinning

namespace RelabeledInverse

open ArbitraryAffine (Word)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem chord_submatrix_eq {n m r : ℕ} (g : UnaryTerms 5 n m)
    (s s₀ : Word 5 m) (i : Fin r → Fin n) (j : Fin r → Fin m)
    (hs : ∀ v, s (j v) = s₀ (j v)) :
    (chordMatrix g s).submatrix i j = (chordMatrix g s₀).submatrix i j := by
  funext u v
  change g (j v) (s (j v) + 1) (i u) - g (j v) (s (j v)) (i u) =
    g (j v) (s₀ (j v) + 1) (i u) - g (j v) (s₀ (j v)) (i u)
  rw [hs v]

theorem transport_thinned_minors {n m x r : ℕ} (g : UnaryTerms 5 n m) (s : Word 5 m)
    (A B : Matrix (Fin x) (Fin x) (ZMod 5)) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (i : Fin x ↪ Fin n) (l j : Fin x ↪ Fin m)
    (hd : Disjoint (Set.range l) (Set.range j)) (e : Fin r ↪ Fin x)
    (hleft : ∀ u v, chordMatrix g s (i u) (l v) = A u v)
    (hright : ∀ u (v : Fin r), chordMatrix g s (i u) (j (e v)) = B u (e v)) :
    HasCommonChordMinors g s r := by
  obtain ⟨mrows, mleft, ha, hb⟩ := secondStage A B hA hB e
  let rows : Fin r ↪ Fin n := mrows.trans i
  let left : Fin r ↪ Fin m := mleft.trans l
  let right : Fin r ↪ Fin m := e.trans j
  have heqL : (chordMatrix g s).submatrix rows left = A.submatrix mrows mleft := by
    funext u v
    exact hleft (mrows u) (mleft v)
  have heqR : (chordMatrix g s).submatrix rows right = B.submatrix mrows e := by
    funext u v
    exact hright (mrows u) v
  have hl : Set.range left ⊆ Set.range l := by
    rintro _ ⟨v, rfl⟩
    exact ⟨mleft v, rfl⟩
  have hr : Set.range right ⊆ Set.range j := by
    rintro _ ⟨v, rfl⟩
    exact ⟨e v, rfl⟩
  exact ⟨rows, left, right, hd.mono hl hr, heqL.symm ▸ ha, heqR.symm ▸ hb⟩

end RelabeledInverse
