import Publication.StructuralRounding.Source.Methods34Tracks
import Publication.StructuralRounding.Source.Methods27Realization

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open Mixed

variable {n : ℕ} {G : FourArcs n}

theorem track_step_cases (e : BaseEdge G) (i : Fin (Interior e+1)) :
    (∃ j : Fin (Interior e), j.val = 0 ∧
      trackVertex e i.castSucc = .inl e.val.1 ∧ trackVertex e i.succ = .inr ⟨e,j⟩) ∨
    (∃ j k : Fin (Interior e), k.val = j.val+1 ∧
      trackVertex e i.castSucc = .inr ⟨e,j⟩ ∧ trackVertex e i.succ = .inr ⟨e,k⟩) ∨
    (∃ j : Fin (Interior e), trackVertex e i.castSucc = .inr ⟨e,j⟩ ∧
      trackVertex e i.succ = .inl e.val.2) := by
  have hm := (track_length_bounds e).1
  rcases track_vertex_cases e i.castSucc with ⟨hi,hx⟩ | ⟨j,hi,hx⟩ | ⟨hi,_⟩ <;>
    rcases track_vertex_cases e i.succ with ⟨hk,hy⟩ | ⟨k,hk,hy⟩ | ⟨hk,hy⟩ <;>
    simp only [Fin.val_castSucc,Fin.val_succ] at hi hk
  all_goals first
    | exact .inl ⟨k,by omega,hx,hy⟩
    | exact .inr (.inl ⟨j,k,by omega,hx,hy⟩)
    | exact .inr (.inr ⟨j,hx,hy⟩)
    | omega

def skeletonRank (rank : FourVertex n → ℕ) : Base n → ℕ
  | .inl x => 3 * rank x
  | .inr false => 3 * rank (.inl 0) + 1
  | .inr true => 3 * rank (.inl 2) + 1

def tokenRank (rank : FourVertex n → ℕ) : Token G → ℕ
  | .inl x => 8 * skeletonRank rank x
  | .inr ⟨e,i⟩ => 8 * skeletonRank rank e.val.1 + i.val+1

theorem ordinary_skeleton_rank (rank : FourVertex n → ℕ)
    (inc : ∀ x y, G x y → rank x < rank y)
    (term : ∀ a b : Fin 4, a < b → rank (.inl a) < rank (.inl b))
    {x y : Base n} (h : baseOrdinary G x y) :
    skeletonRank rank x < skeletonRank rank y := by
  rcases x with x | x <;> rcases y with y | y
  · have hh := inc x y h
    simp [skeletonRank]
    omega
  · cases y
    · change x = .inl 0 at h
      subst x
      simp [skeletonRank]
    · cases h
  · cases x
    · cases h
    · change y = .inl 3 at h
      subst y
      have hh := term 2 3 (by decide)
      simp [skeletonRank]
      omega
  · cases x <;> cases y <;> cases h

theorem residual_rank_increases (rank : FourVertex n → ℕ)
    (inc : ∀ x y, G x y → rank x < rank y)
    (term : ∀ a b : Fin 4, a < b → rank (.inl a) < rank (.inl b))
    {x y : Token G} (h : host G x y) : tokenRank rank x < tokenRank rank y := by
  rcases h with h | h
  · obtain ⟨e,i,rfl,rfl⟩ := ordinary_as_track.mp h
    have hr := ordinary_skeleton_rank rank inc term e.property
    have hl := (track_length_bounds e).2
    rcases track_step_cases e i with ⟨j,_,hx,hy⟩ | ⟨j,k,hk,hx,hy⟩ | ⟨j,hx,hy⟩
    · rw [hx,hy]
      simp [tokenRank] ; omega
    · rw [hx,hy]
      simp [tokenRank]
      omega
    · rw [hx,hy]
      have hj : j.val < Interior e := j.isLt
      simp [tokenRank]
      omega
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hh := term 0 1 (by decide)
      simp [tokenRank,skeletonRank,leftPort,baseTerminal]
      omega
    · simp [tokenRank,skeletonRank,baseTerminal,rightPort]

theorem residual_kind {x y : Token G} (h : host G x y) :
    axGap 2 (tokenAxis x) (tokenAxis y) ∨ axGap 3 (tokenAxis x) (tokenAxis y) :=
  h.imp residual_ordinary_gap residual_mark_gap

theorem host_realization (dag : ForwardDag G) :
    ∃ (N : ℕ) (enc : Token G ≃ Fin N)
      (w : Fin N → Word (N*N+1)) (q : Word (N*N+1)),
      let s := enc (.inl (baseTerminal n 0))
      let t := enc (.inl (baseTerminal n 3))
      let u := enc (.inl (leftPort n))
      let a := enc (.inl (baseTerminal n 1))
      let b := enc (.inl (baseTerminal n 2))
      let z := enc (.inl (rightPort n))
      let H (x y : Fin N) := host G (enc.symm x) (enc.symm y)
      w = literalWord H (fun x => tokenAxis (enc.symm x)) s t ∧ q = literalOutside N ∧
      SeparatedTwoMarkDag w q s t u a b z ∧
      (∀ x y, projected w x y ↔ H x y) ∧
      (∀ x y, directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y) := by
  classical
  let _ := Fintype.ofFinite (Token G)
  let N := Fintype.card (Token G)
  let enc : Token G ≃ Fin N := Fintype.equivFin _
  let s := enc (.inl (baseTerminal n 0))
  let t := enc (.inl (baseTerminal n 3))
  let u := enc (.inl (leftPort n))
  let aa := enc (.inl (baseTerminal n 1))
  let bb := enc (.inl (baseTerminal n 2))
  let z := enc (.inl (rightPort n))
  let H (x y : Fin N) := host G (enc.symm x) (enc.symm y)
  let a (x : Fin N) := tokenAxis (enc.symm x)
  let w := literalWord H a s t
  let q := literalOutside N
  have kind (x y) (h : H x y) : axGap 2 (a x) (a y) ∨ axGap 3 (a x) (a y) := residual_kind h
  have hp (x y) : projected w x y ↔ H x y := literal_projected H a s t kind x y
  have hp' (x y : Token G) : projected w (enc x) (enc y) ↔ host G x y := by
    simpa only [H,Equiv.symm_apply_apply] using hp (enc x) (enc y)
  have ord (x y : Token G) :
      directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y := by
    constructor
    · intro h
      rcases (hp' x y).mp (.inl h) with ho | hm
      · exact ho
      · have h₁ := residual_mark_gap hm
        have h₂ := h.2
        change axGap 2 (a (enc x)) (a (enc y)) at h₂
        simp only [a,Equiv.symm_apply_apply] at h₂
        unfold axGap at h₁ h₂
        omega
    · intro h
      have he := (hp' x y).mpr (.inl h)
      refine ⟨he.elim (fun h => h.1) (fun h => h.1),?_⟩
      change axGap 2 (a (enc x)) (a (enc y))
      simpa only [a,Equiv.symm_apply_apply] using residual_ordinary_gap h
  have mark (x y : Token G) :
      directedGap 3 w (enc x) (enc y) ↔ nativeMark x y := by
    constructor
    · intro h
      rcases (hp' x y).mp (.inr h) with ho | hm
      · exact (gap_exclusive ((ord x y).mpr ho) h).elim
      · exact hm
    · intro h
      have he := (hp' x y).mpr (.inr h)
      refine ⟨he.elim (fun h => h.1) (fun h => h.1),?_⟩
      change axGap 3 (a (enc x)) (a (enc y))
      simpa only [a,Equiv.symm_apply_apply] using residual_mark_gap h
  have distinct : ([s,t,u,aa,bb,z] : List (Fin N)).Nodup := by
    simp [s,t,u,aa,bb,z,List.nodup_cons,baseTerminal,leftPort,rightPort]
  have guard := literal_guard H a s t
    (fun h => (List.nodup_cons.mp distinct).1 (by simp [h]))
    (by simp [a,s,baseTerminal,tokenAxis,baseAxis])
    (by simp [a,t,baseTerminal,tokenAxis,baseAxis]) kind
  have marks (x y : Fin N) :
      directedGap 3 w x y ↔ (x = u ∧ y = aa) ∨ (x = bb ∧ y = z) := by
    have he := mark (enc.symm x) (enc.symm y)
    simpa [nativeMark,u,aa,bb,z,Equiv.symm_apply_eq] using he
  obtain ⟨rank,inc,term⟩ := dag
  exact ⟨N,enc,w,q,rfl,rfl,⟨distinct,guard,marks,
    fun u => tokenRank rank (enc.symm u),fun x y he => residual_rank_increases rank inc term ((hp x y).mp he)⟩,hp,ord⟩

#print axioms host_realization

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
