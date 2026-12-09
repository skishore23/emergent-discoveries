import Publication.StructuralRounding.Source.Methods27Host

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open Mixed

local instance (a b : Fin 7) : Decidable (near a b) := by unfold near; infer_instance
local instance (k : ℕ) (a b : Fin 7) : Decidable (axGap k a b) := by unfold axGap; infer_instance

theorem reverse_gap (a b : Fin 7) :
    axGap 2 a b ∨ axGap 3 a b → ¬ axGap 2 b a ∧ ¬ axGap 3 b a :=
  (by decide : ∀ a b : Fin 7,
    axGap 2 a b ∨ axGap 3 a b → ¬ axGap 2 b a ∧ ¬ axGap 3 b a) a b

theorem exact_gap_separates (a b : Fin 7) :
    axGap 2 a b ∨ axGap 3 a b → ¬ near a b :=
  (by decide : ∀ a b : Fin 7, axGap 2 a b ∨ axGap 3 a b → ¬ near a b) a b

theorem literal_projected {N : ℕ} (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7)
    (s t : Fin N)
    (kind : ∀ x y, E x y → axGap 2 (a x) (a y) ∨ axGap 3 (a x) (a y))
    (x y : Fin N) :
    projected (literalWord E a s t) x y ↔ E x y := by
  have noSelf (x) : ¬ E x x := fun he => exact_gap_separates _ _ (kind x x he)
    ((by decide : ∀ z : Fin 7, near z z) (a x))
  constructor
  · intro h
    have hc := h.elim (fun hg => hg.1) (fun hg => hg.1)
    rcases (literal_contact E a s t hc.1).mp hc with he | he
    · exact he
    · have hr := reverse_gap _ _ (kind y x he)
      exact (h.elim (fun hg => hr.1 hg.2) (fun hg => hr.2 hg.2)).elim
  · intro h
    have hn : x ≠ y := fun eq => noSelf y (eq ▸ h)
    have hc := (literal_contact E a s t hn).mpr (.inl h)
    exact (kind x y h).imp (fun hg => ⟨hc,hg⟩) (fun hg => ⟨hc,hg⟩)

theorem literal_guard {N : ℕ} (E : Fin N → Fin N → Prop) (a : Fin N → Fin 7)
    (s t : Fin N) (hst : s ≠ t) (hs : a s = 0) (ht : a t = 5)
    (kind : ∀ x y, E x y → axGap 2 (a x) (a y) ∨ axGap 3 (a x) (a y)) :
    literalGuard (literalWord E a s t) (literalOutside N) s t := by
  refine ⟨hst,?_,literal_distinct E a s t,?_,?_,?_⟩
  · intro x y hn
    by_cases h : E x y ∨ E y x
    · refine ⟨0,?_⟩
      change ¬ near (a x) (a y)
      exact h.elim (fun hx => exact_gap_separates _ _ (kind x y hx)) (fun hy hn' =>
        exact_gap_separates _ _ (kind y x hy) ((near_swap _ _).mp hn'))
    · have hc : ¬ transNear (literalWord E a s t) x y :=
        fun ht' => h ((literal_contact E a s t hn).mp ht')
      by_contra ha
      exact hc ⟨hn,fun k => Classical.not_not.mp (fun hk => ha ⟨k.succ,hk⟩)⟩
  · intro z
    rw [literal_legal,hs]
    simp only [Ne,eq_self,not_true_eq_false,false_and,false_or]
    exact (by decide : ∀ z : Fin 3, (¬ near (moved 0 z) 0) ↔ z = 2) z
  · intro z
    rw [literal_legal,ht]
    simp only [Ne,eq_self,not_true_eq_false,and_false,false_or]
    exact (by decide : ∀ z : Fin 3, (¬ near (moved 5 z) 0) ↔ z = 0) z
  · exact fun x hs' ht' z => (literal_legal E a s t x z).mpr (.inl ⟨hs',ht'⟩)

theorem token_card (n : ℕ) : Fintype.card (Token n) = n + 6*n*n + 11 := by
  simp [Token,Fintype.card_sum,Fintype.card_prod]
  have he : n*(n*6) = 6*n*n := by ac_rfl
  omega

/-- This outputs the complete pinned literal host, before extracting source paths. -/
theorem realize_host (n : ℕ) (A : Fin n → Fin n → Prop) (a b c e : Fin n) :
    let N := n + 6*n*n + 11
    let d := N*N + 1
    ∃ (enc : Token n ≃ Fin N) (w : Fin N → Word d) (q : Word d),
      let s := enc (old a)
      let t := enc (sink n)
      let H := host A b c e
      literalGuard w q s t ∧
      (∀ x, w (enc x) 0 = axis x) ∧ q 0 = 0 ∧ q 1 = 0 ∧
      (∀ x, w x 1 = if x = s ∨ x = t then 1 else 2) ∧
      (∀ u v, q (pairCoordinate u v) = 1) ∧
      (∀ u v x,
        let missing := u < v ∧ ¬ H (enc.symm u) (enc.symm v) ∧ ¬ H (enc.symm v) (enc.symm u)
        (missing → w x (pairCoordinate u v) = (if x = u then 0 else if x = v then 2 else 1)) ∧
        (¬ missing → w x (pairCoordinate u v) = 1)) ∧
      (∀ x y, projected w (enc x) (enc y) ↔ H x y) ∧
      (∀ x y, Mixed.directedGap 3 w (enc x) (enc y) ↔ markedHost b x y) := by
  classical
  dsimp only
  let N := n + 6*n*n + 11
  let enc : Token n ≃ Fin N := (Fintype.equivFin (Token n)).trans (finCongr (token_card n))
  let H := host A b c e
  let E (x y : Fin N) := H (enc.symm x) (enc.symm y)
  let ax (x : Fin N) := axis (enc.symm x)
  let s := enc (old a)
  let t := enc (sink n)
  let W := literalWord E ax s t
  let Q := literalOutside N
  have kind (x y) (h : E x y) : axGap 2 (ax x) (ax y) ∨ axGap 3 (ax x) (ax y) :=
    (host_kind h).imp id marked_kind
  have hs : ax s = 0 := by simp [ax,s,axis,old]
  have ht : ax t = 5 := by norm_num [ax,t,axis,sink,tail,Fin.ofNat]
  have hst : s ≠ t := fun h => by cases enc.injective h
  have hp (x y : Token n) : projected W (enc x) (enc y) ↔ H x y := by
    simpa [E] using literal_projected E ax s t kind (enc x) (enc y)
  refine ⟨enc,W,Q,literal_guard E ax s t hst hs ht kind,?_,rfl,rfl,fun _ => rfl,
    ?_,?_,hp,?_⟩
  · intro x
    change axis (enc.symm (enc x)) = axis x
    simp
  · intro u v
    rw [coord_format]
    rfl
  · intro u v x
    rw [show W x (pairCoordinate u v) = pairValue E u v x from literal_pair E ax s t u v x]
    change ((u < v ∧ ¬ E u v ∧ ¬ E v u) → _) ∧ ((¬ (u < v ∧ ¬ E u v ∧ ¬ E v u)) → _)
    exact ⟨fun h => by simp only [pairValue,ite_eq_left h,pairMark],
      fun h => by simp only [pairValue,ite_eq_right h]⟩
  · intro x y
    constructor
    · intro h
      have hkind := host_kind ((hp x y).mp (.inr h))
      refine hkind.resolve_left fun h2 => ?_
      have h3 := h.2
      change axGap 3 (ax (enc x)) (ax (enc y)) at h3
      simp only [ax,Equiv.symm_apply_apply] at h3
      unfold axGap at h2 h3
      omega
    · intro hm
      have hc := (hp x y).mpr (marked_host A b c e hm)
      have trans := hc.elim (fun h => h.1) (fun h => h.1)
      refine ⟨trans,?_⟩
      change axGap 3 (ax (enc x)) (ax (enc y))
      simpa [ax] using marked_kind hm

#print axioms realize_host
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
