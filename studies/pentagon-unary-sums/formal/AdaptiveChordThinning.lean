import PhysicalChordThinning
import MatchingAverage
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose

namespace RelabeledInverse

open ArbitraryAffine (Word)
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def enumerate {k : ℕ} (S : Finset (Fin k)) : Fin S.card ↪ Fin k :=
  (S.orderEmbOfFin rfl).toEmbedding

private theorem enumerate_mem {k : ℕ} (S : Finset (Fin k)) (i : Fin S.card) :
    enumerate S i ∈ S := S.orderEmbOfFin_mem rfl i

theorem paired_pivot_sets {n m k : ℕ} (g : UnaryTerms 5 n m) (s₀ : Word 5 m)
    (rows : Fin k ↪ Fin n) (l r : Fin k ↪ Fin m)
    (hd : Disjoint (Set.range l) (Set.range r))
    (hl : IsUnit ((chordMatrix g s₀).submatrix rows l).det)
    (hr : IsUnit ((chordMatrix g s₀).submatrix rows r).det) :
    ∃ p : Word 5 k → Finset (Fin k),
      (∀ u, (p u).card = (Finset.univ.filter fun i => u i = s₀ (l i)).card) ∧
      ∀ s : Word 5 m, HasCommonChordMinors g s
        (((p (s ∘ l)).filter fun i => s (r i) = s₀ (r i)).card) := by
  classical
  let P (u : Word 5 k) := Finset.univ.filter fun i => u i = s₀ (l i)
  have hfirst (u : Word 5 k) := firstStage
    ((chordMatrix g s₀).submatrix rows l) ((chordMatrix g s₀).submatrix rows r)
    hl hr (enumerate (P u))
  choose chosenRows pivots hL hR using hfirst
  let p (u : Word 5 k) : Finset (Fin k) := Finset.univ.map (pivots u)
  refine ⟨p, fun u => by simp [p, P], ?_⟩
  intro s
  let u : Word 5 k := s ∘ l
  let Q := (Finset.univ : Finset (Fin (P u).card)).filter
    fun j => s (r (pivots u j)) = s₀ (r (pivots u j))
  have hQ : Q.map (pivots u) = (p u).filter (fun j => s (r j) = s₀ (r j)) := by
    ext j
    simp only [Q, p, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  change HasCommonChordMinors g s ((p u).filter _).card
  rw [← hQ, Finset.card_map]
  let A := ((chordMatrix g s₀).submatrix rows l).submatrix (chosenRows u) (enumerate (P u))
  let B := ((chordMatrix g s₀).submatrix rows r).submatrix (chosenRows u) (pivots u)
  let l' := (enumerate (P u)).trans l
  let r' := (pivots u).trans r
  have hd' : Disjoint (Set.range l') (Set.range r') := by
    apply hd.mono
    · rintro _ ⟨i, rfl⟩
      exact ⟨enumerate (P u) i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨pivots u i, rfl⟩
  apply transport_thinned_minors g s A B (hL u) (hR u)
    ((chosenRows u).trans rows) l' r' hd' (enumerate Q)
  · intro i j
    have hm := (Finset.mem_filter.mp (enumerate_mem (P u) j)).2
    change s (l (enumerate (P u) j)) = _ at hm
    simp only [A, l', chordMatrix, Matrix.submatrix_apply, Function.Embedding.trans_apply, hm]
  · intro i j
    have hm := (Finset.mem_filter.mp (enumerate_mem Q j)).2
    simp only [B, r', chordMatrix, Matrix.submatrix_apply, Function.Embedding.trans_apply, hm]

end RelabeledInverse
