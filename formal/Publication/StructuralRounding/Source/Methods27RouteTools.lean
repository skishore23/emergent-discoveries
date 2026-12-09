import Publication.StructuralRounding.Source.Methods27TrackUniqueness

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open MiddleBoundary

variable {V U : Type} {A : V → V → Prop} {B : U → U → Prop}
  {K : V → Prop} {J : U → Prop} {s t : V} {n : ℕ}

def Chain.slice (P : Chain A K s t n) (i j : Fin (n+1)) (h : i ≤ j) :
    Chain A K (P.vertex i) (P.vertex j) (j.val-i.val) := by
  have hij : i.val ≤ j.val := h
  let e (k : Fin (j.val-i.val+1)) : Fin (n+1) := ⟨i.val+k.val,by omega⟩
  refine ⟨P.vertex ∘ e,?_,?_,?_,fun k => P.kept (e k)⟩
  · have he : e 0 = i := Fin.ext (Nat.add_zero _)
    exact congrArg P.vertex he
  · have he : e (Fin.last _) = j := Fin.ext (by dsimp [e]; omega)
    exact congrArg P.vertex he
  · intro k
    exact P.adjacent _ _ (by dsimp [e]; omega)

theorem Chain.walk (P : Chain A K s t n) : Walk A K s t := by
  have hp (k : ℕ) (hk : k ≤ n) : Walk A K (P.vertex 0) (P.vertex ⟨k,by omega⟩) := by
    induction k with
    | zero => exact .refl _ (P.kept 0)
    | succ k ih =>
      let z : Fin n := ⟨k,by omega⟩
      exact (ih (by omega)).snoc (P.step z) (P.kept z.succ)
  have h := hp n le_rfl
  change Walk A K (P.vertex 0) (P.vertex (Fin.last n)) at h
  rwa [P.first,P.last] at h

theorem walk_chain (P : Walk A K s t) : ∃ m, Nonempty (Chain A K s t m) := by
  induction P with
  | refl x hx =>
    exact ⟨0,⟨⟨fun _ => x,rfl,rfl,fun k => k.elim0,fun _ => hx⟩⟩⟩
  | @step x y z hx hxy _ ih =>
    obtain ⟨m,⟨Q⟩⟩ := ih
    let f : Fin (m+1+1) → V := Fin.cons x Q.vertex
    refine ⟨m+1,⟨⟨f,rfl,?_ ,?_ ,?_⟩⟩⟩
    · change Q.vertex (Fin.last m) = z
      exact Q.last
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change A x (Q.vertex 0)
        rwa [Q.first]
      · exact Q.step j
    · exact Fin.cases hx Q.kept

theorem walk_map_stutter (P : Walk A K s t) (f : V → U)
    (keep : ∀ x, K x → J (f x))
    (step : ∀ x y, K x → K y → A x y → f x = f y ∨ B (f x) (f y)) :
    Walk B J (f s) (f t) := by
  induction P with
  | refl x h => exact .refl _ (keep x h)
  | @step x y z hx hxy hrest ih =>
    rcases step x y hx hrest.first hxy with h | h
    · rwa [h]
    · exact .step (keep x hx) h ih

theorem source_simple_on_walk {m : ℕ} {G : Fin m → Fin m → Prop}
    {S : Fin m → Prop} {x y : Fin m} (h : Walk G S x y) :
    ∃ P : SimplePath G x y, ∀ i, S (P.vertex i) := by
  obtain ⟨n,⟨P⟩⟩ := walk_chain h
  obtain ⟨k,Q,inj,_⟩ := P.shortest
  exact ⟨⟨k,⟨Q.vertex,inj⟩,Q.first,Q.last,Q.step⟩,Q.kept⟩

#print axioms source_simple_on_walk
#print axioms walk_map_stutter
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
