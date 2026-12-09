import Publication.StructuralRounding.Source.Methods26CollapseRecognitionStatement
import Publication.StructuralRounding.Source.Methods22Threshold

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

structure Chain {V : Type} (A : V → V → Prop) (K : V → Prop) (s t : V) (n : ℕ) where
  vertex : Fin (n + 1) → V
  first : vertex 0 = s
  last : vertex (Fin.last n) = t
  step : ∀ i : Fin n, A (vertex i.castSucc) (vertex i.succ)
  kept : ∀ i, K (vertex i)

namespace Chain

variable {V : Type} {A : V → V → Prop} {K : V → Prop} {s t : V} {n : ℕ}

theorem adjacent (P : Chain A K s t n) (a b : Fin (n+1)) (h : a.val + 1 = b.val) :
    A (P.vertex a) (P.vertex b) := by
  let i : Fin n := ⟨a.val, by omega⟩
  have ha : i.castSucc = a := Fin.ext rfl
  have hb : i.succ = b := Fin.ext h
  rw [← ha,← hb]
  exact P.step i

def chord (P : Chain A K s t n) (i j : Fin (n+1))
    (hlt : i.val + 1 < j.val) (h : A (P.vertex i) (P.vertex j)) :
    Chain A K s t (n - (j.val - i.val - 1)) := by
  let e := j.val - i.val - 1
  have he : 0 < e := by dsimp [e]; omega
  have heb : e ≤ n := by dsimp [e]; omega
  let g (k : Fin (n-e+1)) : Fin (n+1) :=
    ⟨if k.val ≤ i.val then k.val else k.val + e, by split <;> omega⟩
  refine ⟨P.vertex ∘ g, ?_, ?_, ?_, fun k => P.kept (g k)⟩
  · have h0 : g 0 = 0 := by apply Fin.ext; simp [g]
    exact (congrArg P.vertex h0).trans P.first
  · have hn : g (Fin.last (n-e)) = Fin.last n := by
      have hh : ¬ n-e ≤ i.val := by dsimp [e]; omega
      apply Fin.ext
      simp [g,hh,Nat.sub_add_cancel heb]
    exact (congrArg P.vertex hn).trans P.last
  · intro k
    change A (P.vertex (g k.castSucc)) (P.vertex (g k.succ))
    by_cases hk : k.val = i.val
    · have h1 : g k.castSucc = i := by apply Fin.ext; simp [g,hk]
      have h2 : g k.succ = j := by
        apply Fin.ext
        simp only [g,Fin.val_succ,hk]
        rw [ite_eq_right (by omega)]
        dsimp [e]
        omega
      rwa [h1,h2]
    · apply P.adjacent
      simp only [g,Fin.val_castSucc, Fin.val_succ]
      split <;> split <;> omega

def trimLoop (P : Chain A K s t n) (i j : Fin (n+1))
    (hlt : i < j) (h : P.vertex i = P.vertex j) :
    Chain A K s t (n - (j.val - i.val)) := by
  let e := j.val - i.val
  have hij : i.val < j.val := hlt
  have heb : e ≤ n := by dsimp [e]; omega
  let g (k : Fin (n-e+1)) : Fin (n+1) :=
    ⟨if k.val < i.val then k.val else k.val + e, by split <;> omega⟩
  refine ⟨P.vertex ∘ g, ?_, ?_, ?_, fun k => P.kept (g k)⟩
  · by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      have h0 : g 0 = j := by
        apply Fin.ext
        simp [g,hi,e]
      change P.vertex (g 0) = s
      rw [h0,← h,hi',P.first]
    · have h0 : g 0 = 0 := by
        apply Fin.ext
        simp [g,Nat.pos_of_ne_zero hi]
      exact (congrArg P.vertex h0).trans P.first
  · have hn : g (Fin.last (n-e)) = Fin.last n := by
      have hh : ¬ n-e < i.val := by dsimp [e]; omega
      apply Fin.ext
      simp [g,hh,Nat.sub_add_cancel heb]
    exact (congrArg P.vertex hn).trans P.last
  · intro k
    change A (P.vertex (g k.castSucc)) (P.vertex (g k.succ))
    by_cases hk : k.val + 1 = i.val
    · have h1 : g k.castSucc = ⟨k.val, by omega⟩ := by
        apply Fin.ext
        simp [g,show k.val < i.val by omega]
      have h2 : g k.succ = j := by
        apply Fin.ext
        simp only [g,Fin.val_succ,hk,lt_self_iff_false,ite_false]
        dsimp [e]
        omega
      rw [h1,h2,← h]
      exact P.adjacent _ _ hk
    · apply P.adjacent
      simp only [g,Fin.val_castSucc, Fin.val_succ]
      split <;> split <;> omega

theorem shortest {n : ℕ} (P : Chain A K s t n) :
    ∃ (m : ℕ) (Q : Chain A K s t m), Function.Injective Q.vertex ∧
      ∀ i j : Fin (m+1), i.val + 1 < j.val → ¬ A (Q.vertex i) (Q.vertex j) := by
  classical
  have h := show ∃ m, Nonempty (Chain A K s t m) from ⟨n,⟨P⟩⟩
  let m := Nat.find h
  have hmin (r) (hr : r < m) : ¬ Nonempty (Chain A K s t r) := Nat.find_min h hr
  obtain ⟨Q⟩ := Nat.find_spec h
  change Chain A K s t m at Q
  refine ⟨m,Q,?_ ,?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with hn | he | hn
    · exact (hmin _ (by have := i.isLt; have := j.isLt; change i.val < j.val at hn; omega)
        ⟨Q.trimLoop i j hn hij⟩).elim
    · exact he
    · exact (hmin _ (by have := i.isLt; have := j.isLt; change j.val < i.val at hn; omega)
        ⟨Q.trimLoop j i hn hij.symm⟩).elim
  · intro i j hij hA
    exact hmin _ (by have := j.isLt; omega) ⟨Q.chord i j hij hA⟩

end Chain

#print axioms Chain.shortest
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
