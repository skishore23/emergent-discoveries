import Publication.StructuralRounding.Source.Methods14MixedStatement
import Publication.StructuralRounding.Source.Methods09Tracks

namespace Emergent.StructuralMethods.VertexCoverTransfer.Mixed

local instance (a b : Fin 7) : Decidable (near a b) := by unfold near; infer_instance
local instance (a b : Fin 7) : Decidable (gap a b) := by unfold gap; infer_instance

variable {n d₀ : ℕ}
variable (old : Fin n → Word d₀)

abbrev Token := Fin n ⊕ (GapThreeArc old × (Bool × Fin 7))

noncomputable instance : Fintype (GapThreeArc old) := Fintype.ofFinite _

def base (u : Fin n) : Token old := .inl u
def left (p : GapThreeArc old) (k : Fin 7) : Token old := .inr (p,false,k)
def right (p : GapThreeArc old) (k : Fin 7) : Token old := .inr (p,true,k)

def axis : Token old → Fin 7
  | .inl u => old u 0
  | .inr (p,false,k) => bumped (old p.val.1 0) (k.val+1)
  | .inr (p,true,k) => bumped (old p.val.2 0) k.val

def tokenOwner : Token old → Fin n
  | .inl u => u
  | .inr (p,false,_) => p.val.1
  | .inr (p,true,_) => p.val.2

def expose (q₀ : Word d₀) : Token old → Prop
  | .inl u => ∀ k : Fin d₀, near (old u k.succ) (q₀ k.succ)
  | .inr _ => False

inductive TrackArrow : Token old → Token old → Prop
  | baseEdge (u v : Fin n) (h : directedGap 2 old u v) :
      TrackArrow (base old u) (base old v)
  | first (p : GapThreeArc old) : TrackArrow (base old p.val.1) (left old p 0)
  | leftStep (p : GapThreeArc old) (k : Fin 6) :
      TrackArrow (left old p k.castSucc) (left old p k.succ)
  | rightStep (p : GapThreeArc old) (k : Fin 6) :
      TrackArrow (right old p k.castSucc) (right old p k.succ)
  | last (p : GapThreeArc old) : TrackArrow (right old p 6) (base old p.val.2)

def PortArrow (a b : Token old) : Prop :=
  ∃ p : GapThreeArc old, a = left old p 6 ∧ b = right old p 0

def relation (a b : Token old) : Prop :=
  (TrackArrow old a b ∨ TrackArrow old b a) ∨ (PortArrow old a b ∨ PortArrow old b a)

theorem relation_sym (a b : Token old) : relation old a b ↔ relation old b a := by
  unfold relation
  exact or_congr or_comm or_comm

def axGap (k : ℕ) (a b : Fin 7) : Prop := (b.val+7-a.val)%7 = k

local instance (k : ℕ) (a b : Fin 7) : Decidable (axGap k a b) := by
  unfold axGap
  infer_instance

theorem bumped_zero (a : Fin 7) : bumped a 0 = a :=
  (by decide : ∀ a : Fin 7, bumped a 0 = a) a

theorem bumped_seven (a : Fin 7) : bumped a 7 = a :=
  (by decide : ∀ a : Fin 7, bumped a 7 = a) a

theorem track_gap {a b : Token old} (h : TrackArrow old a b) :
    axGap 2 (axis old a) (axis old b) := by
  cases h with
  | baseEdge u v h => exact h.2
  | first p =>
    change gap (old p.val.1 0) (bumped (old p.val.1 0) 1)
    simpa only [bumped_zero] using bumped_succ_gap (old p.val.1 0) 0
  | leftStep p k =>
    exact bumped_succ_gap (old p.val.1 0) (k.val+1)
  | rightStep p k =>
    exact bumped_succ_gap (old p.val.2 0) k.val
  | last p =>
    change gap (bumped (old p.val.2 0) 6) (old p.val.2 0)
    have hh := bumped_succ_gap (old p.val.2 0) 6
    change gap (bumped (old p.val.2 0) 6) (bumped (old p.val.2 0) 7) at hh
    rwa [bumped_seven] at hh

theorem port_gap {a b : Token old} (h : PortArrow old a b) :
    axGap 3 (axis old a) (axis old b) := by
  obtain ⟨p,rfl,rfl⟩ := h
  change axGap 3 (bumped (old p.val.1 0) 7) (bumped (old p.val.2 0) 0)
  rw [bumped_seven,bumped_zero]
  exact p.property.2

theorem gap_three_table (a b : Fin 7) (s t : Fin 3) (h : axGap 3 a b) :
    (¬ near (moved a s) (moved b t)) ↔ ¬ (s = 2 ∧ t = 0) :=
  (by decide : ∀ (a b : Fin 7) (s t : Fin 3), axGap 3 a b →
    ((¬ near (moved a s) (moved b t)) ↔ ¬ (s = 2 ∧ t = 0))) a b s t h

theorem gap_three_apart (a b : Fin 7) (h : axGap 3 a b) : ¬ near a b :=
  (by decide : ∀ a b : Fin 7, axGap 3 a b → ¬ near a b) a b h

theorem gap_distinct (a b : Fin 7)
    (h : axGap 2 a b ∨ axGap 3 a b) : a ≠ b :=
  (by decide : ∀ a b : Fin 7, axGap 2 a b ∨ axGap 3 a b → a ≠ b) a b h

theorem gap_two_excl (a b : Fin 7) (h : axGap 2 a b) :
    ¬ axGap 3 a b ∧ ¬ axGap 3 b a ∧ ¬ axGap 2 b a :=
  (by decide : ∀ a b : Fin 7, axGap 2 a b →
    ¬ axGap 3 a b ∧ ¬ axGap 3 b a ∧ ¬ axGap 2 b a) a b h

theorem gap_three_excl (a b : Fin 7) (h : axGap 3 a b) :
    ¬ axGap 2 a b ∧ ¬ axGap 2 b a ∧ ¬ axGap 3 b a :=
  (by decide : ∀ a b : Fin 7, axGap 3 a b →
    ¬ axGap 2 a b ∧ ¬ axGap 2 b a ∧ ¬ axGap 3 b a) a b h

theorem all_gaps (a b : Fin 7) (h : ¬ near a b) :
    axGap 2 a b ∨ axGap 2 b a ∨ axGap 3 a b ∨ axGap 3 b a :=
  (by decide : ∀ a b : Fin 7, ¬ near a b →
    axGap 2 a b ∨ axGap 2 b a ∨ axGap 3 a b ∨ axGap 3 b a) a b h

#print axioms track_gap
#print axioms port_gap
#print axioms gap_three_table

end Emergent.StructuralMethods.VertexCoverTransfer.Mixed
