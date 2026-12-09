import Publication.StructuralRounding.Source.Methods44TypedProductStatement

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open Mixed MiddleBoundary
open LinearResidual (OrdinaryReach RetainedReach Blocked ExactRepair)

variable {n N d : ℕ} {G : FourArcs n} {D : Finset (Fin n)}

theorem unranked_host_realization :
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
      ThirdsChain.SeparatedTwoMarkGuard w q s t u a b z ∧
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
  exact ⟨N,enc,w,q,rfl,rfl,⟨distinct,guard,marks⟩,hp,ord⟩

theorem unranked_native_repair_core (enc : Token G ≃ Fin N) (w : Fin N → Word d) (q : Word d)
    (guard : ThirdsChain.SeparatedTwoMarkGuard w q (enc (.inl (baseTerminal n 0)))
      (enc (.inl (baseTerminal n 3))) (enc (.inl (leftPort n)))
      (enc (.inl (baseTerminal n 1))) (enc (.inl (baseTerminal n 2))) (enc (.inl (rightPort n))))
    (ord : ∀ x y, Mixed.directedGap 2 w (enc x) (enc y) ↔ nativeOrdinary G x y) :
    ExactRepair w q (D.map (core enc)) ↔ ThreeRequests G D := by
  let s := enc (.inl (baseTerminal n 0))
  let t := enc (.inl (baseTerminal n 3))
  let u := enc (.inl (leftPort n))
  let a := enc (.inl (baseTerminal n 1))
  let b := enc (.inl (baseTerminal n 2))
  let z := enc (.inl (rightPort n))
  let B := Blocked (Mixed.directedGap 2 w) (D.map (core enc))
  have hsu : OrdinaryReach w (D.map (core enc)) s u := by
    let e : BaseEdge G := ⟨(baseTerminal n 0,leftPort n),rfl⟩
    exact (walk_encode_iff enc w ord _ _).mpr (ordinary_track_walk e trivial trivial)
  have hzt : OrdinaryReach w (D.map (core enc)) z t := by
    let e : BaseEdge G := ⟨(rightPort n,baseTerminal n 3),rfl⟩
    exact (walk_encode_iff enc w ord _ _).mpr (ordinary_track_walk e trivial trivial)
  have h₁ : B s b ↔ ¬ RetainedReach G (kept D) (.inl 0) (.inl 2) :=
    not_congr (ordinary_reach_source enc w ord 0 2)
  have h₂ : B s t ↔ ¬ RetainedReach G (kept D) (.inl 0) (.inl 3) :=
    not_congr (ordinary_reach_source enc w ord 0 3)
  have h₃ : B a t ↔ ¬ RetainedReach G (kept D) (.inl 1) (.inl 3) :=
    not_congr (ordinary_reach_source enc w ord 1 3)
  have hs : ¬ B s u := fun h => h hsu
  have ht : ¬ B z t := fun h => h hzt
  have repair_eq : ExactRepair w q (D.map (core enc)) ↔
      B s t ∧ (B s u ∨ B a t) ∧ (B s b ∨ B z t) :=
    repair_disjunctions guard.2.1 guard.2.2
  rw [repair_eq]
  simp only [hs,ht,false_or,or_false,h₁,h₂,h₃,ThreeRequests]
  tauto

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
