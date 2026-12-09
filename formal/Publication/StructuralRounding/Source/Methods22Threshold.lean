import Publication.StructuralRounding.Source.Methods22Walk
import Publication.StructuralRounding.Source.Methods15Actions

namespace Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary
open Mixed

abbrev Node (N : ℕ) := Fin N × Bool
def bit (s : Fin 3) (b : Bool) : Prop := if b then s = 2 else 1 ≤ s
local instance (s : Fin 3) (b : Bool) : Decidable (bit s b) := by unfold bit; infer_instance
local instance (a b : Fin 7) : Decidable (near a b) := by unfold near; infer_instance

theorem bit_order (s t : Fin 3) : s ≤ t ↔ ∀ b, bit s b → bit t b :=
  (by decide : ∀ s t : Fin 3, s ≤ t ↔ ∀ b, bit s b → bit t b) s t
theorem bit_cross (s t : Fin 3) : ¬ (s = 2 ∧ t = 0) ↔ (bit s true → bit t false) :=
  (by decide : ∀ s t : Fin 3, ¬ (s = 2 ∧ t = 0) ↔ (bit s true → bit t false)) s t
theorem bit_down (s : Fin 3) : bit s true → bit s false :=
  (by decide : ∀ s : Fin 3, bit s true → bit s false) s
theorem bit_top (b : Bool) : bit 2 b := (by decide : ∀ b, bit 2 b) b
theorem bit_bottom (b : Bool) : ¬ bit 0 b := (by decide : ∀ b, ¬ bit 0 b) b

variable {N d : ℕ} {w : Fin N → Word d} {q : Word d}
inductive Arc (w : Fin N → Word d) : Node N → Node N → Prop
  | down (i) : Arc w (i,true) (i,false)
  | ordered (i j b) : directedGap 2 w i j → Arc w (i,b) (j,b)
  | crossed (i j) : directedGap 3 w i j → Arc w (i,true) (j,false)

def ForceTrue (w : Fin N → Word d) (q : Word d) (x : Node N) : Prop :=
  ∀ s, apart (shift (w x.1) s) q → bit s x.2
def ForceFalse (w : Fin N → Word d) (q : Word d) (x : Node N) : Prop :=
  ∀ s, apart (shift (w x.1) s) q → ¬ bit s x.2

theorem unary_exact (i : Fin N) (s : Fin 3) :
    apart (shift (w i) s) q ↔
      (∀ b, ForceTrue w q (i,b) → bit s b) ∧
      (∀ b, ForceFalse w q (i,b) → ¬ bit s b) := by
  unfold ForceTrue ForceFalse
  simp only [old_unary]
  by_cases h : Mixed.expose w q (Mixed.base w i)
  · simp only [h,not_true_eq_false,false_or]
    exact (by decide : ∀ (a z : Fin 7) (s : Fin 3),
      (¬ near (moved a s) z) ↔
      (∀ b, (∀ r : Fin 3, ¬ near (moved a r) z → bit r b) → bit s b) ∧
      (∀ b, (∀ r : Fin 3, ¬ near (moved a r) z → ¬ bit r b) → ¬ bit s b))
      (w i 0) (q 0) s
  · simp only [h,not_false_eq_true,true_or,true_implies]
    exact ⟨fun _ => ⟨fun b hb => hb s, fun b hb => hb s⟩, fun _ => trivial⟩

theorem ordered_apart {i j : Fin N} (h : directedGap 2 w i j) (s t : Fin 3) :
    apart (shift (w i) s) (shift (w j) t) ↔ s ≤ t := by
  rw [old_pair h.1.1]
  simpa only [h.1,not_true_eq_false,false_or] using (gap_order _ _ s t h.2)

theorem crossed_apart {i j : Fin N} (h : directedGap 3 w i j) (s t : Fin 3) :
    apart (shift (w i) s) (shift (w j) t) ↔ ¬ (s = 2 ∧ t = 0) := by
  rw [old_pair h.1.1]
  simpa only [h.1,not_true_eq_false,false_or] using (gap_three_table _ _ s t h.2)

theorem apart_symm {u v : Word d} (h : apart u v) : apart v u := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun hn => hk ((near_swap _ _).mp hn)⟩

abbrev Retained (S : Finset (Fin N)) (x : Node N) := x.1 ∈ S

theorem conflict_impossible {S : Finset (Fin N)} {x y : Node N}
    (hw : Walk (Arc w) (Retained S) x y)
    (hx : ForceTrue w q x) (hy : ForceFalse w q y) :
    ¬ ∃ f, repaired w q f ∧ keptOn S f := by
  rintro ⟨f,hf,hk⟩
  let p (i : Fin N) := (f i).getD 0
  have hp (i) (hi : i ∈ S) : f i = some (p i) := by
    obtain ⟨s,hs⟩ := hk i hi
    simp [p,hs]
  have pass : ∀ u v, Retained S u → Retained S v → Arc w u v →
      bit (p u.1) u.2 → bit (p v.1) v.2 := by
    intro u v hu hv he
    cases he with
    | down => exact bit_down _
    | ordered i j b h =>
      exact (bit_order _ _).mp ((ordered_apart h _ _).mp
        (hf.2 i j h.1.1 _ _ (hp i hu) (hp j hv))) b
    | crossed i j h =>
      exact (bit_cross _ _).mp ((crossed_apart h _ _).mp
        (hf.2 i j h.1.1 _ _ (hp i hu) (hp j hv)))
  exact hy _ (hf.1 _ _ (hp _ hw.last))
    (hw.propagate (P := fun v => bit (p v.1) v.2) pass (hx _ (hf.1 _ _ (hp _ hw.first))))

theorem repair_from_no_conflict {S : Finset (Fin N)}
    (pack : ∀ i j, i ≠ j → apart (w i) (w j))
    (safe : ∀ x y, Walk (Arc w) (Retained S) x y →
      ForceTrue w q x → ¬ ForceFalse w q y) :
    ∃ f, repaired w q f ∧ keptOn S f := by
  classical
  let T (y : Node N) := ∃ x, ForceTrue w q x ∧ Walk (Arc w) (Retained S) x y
  have start (x : Node N) (hx : Retained S x) (ht : ForceTrue w q x) : T x :=
    ⟨x,ht,.refl _ hx⟩
  have push (x y : Node N) (hy : Retained S y) (h : Arc w x y) (ht : T x) : T y := by
    obtain ⟨o,ho,hw⟩ := ht
    exact ⟨o,ho,hw.snoc h hy⟩
  let p (i : Fin N) : Fin 3 := if T (i,true) then 2 else if T (i,false) then 1 else 0
  have phase (i : Fin N) (hi : i ∈ S) (b : Bool) : bit (p i) b ↔ T (i,b) := by
    by_cases hu : T (i,true)
    · have hl := push (i,true) (i,false) hi (.down i) hu
      cases b <;> simp [p,hu,hl,bit]
    · by_cases hl : T (i,false)
      · cases b <;> simp [p,hu,hl,bit]
      · cases b <;> simp [p,hu,hl,bit]
  let f (i : Fin N) := if i ∈ S then some (p i) else none
  have recover (i : Fin N) (s : Fin 3) (h : f i = some s) : i ∈ S ∧ p i = s := by
    by_cases hi : i ∈ S <;> simp_all [f]
  refine ⟨f,⟨?_,?_⟩,fun i hi => ⟨p i,by simp [f,hi]⟩⟩
  · intro i s h
    obtain ⟨hi,rfl⟩ := recover i s h
    apply (unary_exact i (p i)).mpr
    refine ⟨fun b hb => (phase i hi b).mpr (start (i,b) hi hb), ?_⟩
    intro b hb hs
    obtain ⟨o,ho,hw⟩ := (phase i hi b).mp hs
    exact safe o (i,b) hw ho hb
  · intro i j hn s t hs ht
    obtain ⟨hi,rfl⟩ := recover i s hs
    obtain ⟨hj,rfl⟩ := recover j t ht
    have ord {u v : Fin N} (hu : u ∈ S) (hv : v ∈ S) (h : directedGap 2 w u v) :
        apart (shift (w u) (p u)) (shift (w v) (p v)) := by
      apply (ordered_apart h _ _).mpr
      apply (bit_order _ _).mpr
      exact fun b hb => (phase v hv b).mpr
        (push (u,b) (v,b) hv (.ordered u v b h) ((phase u hu b).mp hb))
    have cross {u v : Fin N} (hu : u ∈ S) (hv : v ∈ S) (h : directedGap 3 w u v) :
        apart (shift (w u) (p u)) (shift (w v) (p v)) := by
      apply (crossed_apart h _ _).mpr
      apply (bit_cross _ _).mpr
      exact fun hb => (phase v hv false).mpr
        (push (u,true) (v,false) hv (.crossed u v h) ((phase u hu true).mp hb))
    by_cases h : transNear w i j
    · rcases old_four pack h with h | h | h | h
      · exact ord hi hj h
      · exact apart_symm (ord hj hi h)
      · exact cross hi hj h
      · exact apart_symm (cross hj hi h)
    · exact (old_pair hn _ _).mpr (.inl h)

theorem blocked_iff_walk {S : Finset (Fin N)}
    (pack : ∀ i j, i ≠ j → apart (w i) (w j)) :
    (¬ ∃ f, repaired w q f ∧ keptOn S f) ↔
    ∃ x y, Walk (Arc w) (Retained S) x y ∧ ForceTrue w q x ∧ ForceFalse w q y := by
  classical
  constructor
  · intro h
    by_contra hn
    exact h (repair_from_no_conflict pack (fun x y hw hx hy => hn ⟨x,y,hw,hx,hy⟩))
  · rintro ⟨x,y,hw,hx,hy⟩
    exact conflict_impossible hw hx hy

#print axioms blocked_iff_walk
end Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary
