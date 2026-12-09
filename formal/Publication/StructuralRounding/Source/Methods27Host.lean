import Publication.StructuralRounding.Source.Methods27Coordinates

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open Mixed

theorem consecutive_cons {α : Type} (a : α) (xs : List α) (x y : α) :
    consecutive (a :: xs) x y ↔
      (x = a ∧ ∃ ys, xs = y :: ys) ∨ consecutive xs x y := by
  constructor
  · rintro ⟨u,v,h⟩
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at h
      exact .inl ⟨h.1.symm,v,h.2⟩
    | cons b u =>
      simp only [List.cons_append,List.cons.injEq] at h
      exact .inr ⟨u,v,h.2⟩
  · rintro (⟨rfl,v,h⟩ | ⟨u,v,h⟩)
    · exact ⟨[],v,congrArg (List.cons x) h⟩
    · exact ⟨a::u,v,congrArg (List.cons a) h⟩

theorem consecutive_empty {α : Type} (x y : α) : ¬ consecutive [] x y := by
  rintro ⟨u,v,h⟩
  cases u <;> contradiction

theorem consecutive_pair_cons {α : Type} (a b : α) (xs : List α) (x y : α) :
    consecutive (a :: b :: xs) x y ↔ (x = a ∧ y = b) ∨ consecutive (b :: xs) x y := by
  rw [consecutive_cons]
  simp [eq_comm]

theorem consecutive_single {α : Type} (x y a : α) : ¬ consecutive [a] x y := by
  simp [consecutive_cons,consecutive_empty]

def markedHost {n : ℕ} (b : Fin n) (x y : Token n) : Prop :=
  (x = old b ∧ y = bridge 0) ∨ (x = bridge 0 ∧ y = bridge 1)

theorem wire_expand {n : ℕ} (u v : Fin n) :
    [old u] ++ List.ofFn (wire u v) ++ [old v] =
      [old u,wire u v 0,wire u v 1,wire u v 2,wire u v 3,wire u v 4,wire u v 5,old v] := rfl

theorem bridge_expand {n : ℕ} (b c : Fin n) :
    [old b] ++ List.ofFn bridge ++ [old c] =
      [old b,bridge 0,bridge 1,bridge 2,bridge 3,bridge 4,old c] := rfl

theorem tail_expand {n : ℕ} (e : Fin n) :
    [old e] ++ List.ofFn tail =
      [old e,tail 0,tail 1,tail 2,tail 3,tail 4,tail 5] := rfl

theorem wire_axial {n : ℕ} (u v : Fin n) {x y : Token n}
    (h : consecutive ([old u] ++ List.ofFn (wire u v) ++ [old v]) x y) :
    axGap 2 (axis x) (axis y) := by
  rw [wire_expand] at h
  simp only [consecutive_pair_cons,consecutive_single,or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (norm_num [axGap,axis,wire,tail,bridge,old,Fin.ofNat])

theorem tail_axial {n : ℕ} (e : Fin n) {x y : Token n}
    (h : consecutive ([old e] ++ List.ofFn tail) x y) : axGap 2 (axis x) (axis y) := by
  rw [tail_expand] at h
  simp only [consecutive_pair_cons,consecutive_single,or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (norm_num [axGap,axis,wire,tail,bridge,old,Fin.ofNat])

theorem bridge_axial {n : ℕ} (b c : Fin n) {x y : Token n}
    (h : consecutive ([old b] ++ List.ofFn bridge ++ [old c]) x y) :
    axGap 2 (axis x) (axis y) ∨ markedHost b x y := by
  rw [bridge_expand] at h
  simp only [consecutive_pair_cons,consecutive_single,or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  all_goals left; norm_num [axGap,axis,bridge,old,Fin.ofNat]

theorem host_kind {n : ℕ} {A : Fin n → Fin n → Prop} {b c e : Fin n} {x y : Token n}
    (h : host A b c e x y) : axGap 2 (axis x) (axis y) ∨ markedHost b x y := by
  rcases h with ⟨u,v,_,_,h⟩ | h | h
  · exact .inl (wire_axial u v h)
  · exact bridge_axial b c h
  · exact .inl (tail_axial e h)

theorem marked_kind {n : ℕ} {b : Fin n} {x y : Token n} (h : markedHost b x y) :
    axGap 3 (axis x) (axis y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> (norm_num [axGap,axis,wire,tail,bridge,old,Fin.ofNat])

theorem marked_host {n : ℕ} (A : Fin n → Fin n → Prop) (b c e : Fin n) {x y : Token n}
    (h : markedHost b x y) : host A b c e x y := by
  apply Or.inr ∘ Or.inl
  rw [bridge_expand]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨[],_,rfl⟩
  · exact ⟨[old b],_,rfl⟩

#print axioms host_kind
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
