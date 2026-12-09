import Publication.StructuralRounding.Source.Methods09Geometry
import Publication.StructuralRounding.Source.Methods09Transfer
import Mathlib.Data.Fintype.EquivFin

namespace Emergent.StructuralMethods.VertexCoverTransfer

local instance (a b : Fin 7) : Decidable (gap a b) := by
  unfold gap
  infer_instance

variable {n : ℕ}

abbrev Middle (c : Fin n → Fin 3) := {u // c u = 1}
abbrev Edge (E : Fin n → Fin n → Prop) (c : Fin n → Fin 3) :=
  {p : Fin n × Fin n // E p.1 p.2 ∧ c p.1 < c p.2}
abbrev Aux (E : Fin n → Fin n → Prop) (c : Fin n → Fin 3) :=
  (Middle c × Fin 5) ⊕ (Edge E c × Fin 5)
abbrev Shape (E : Fin n → Fin n → Prop) (c : Fin n → Fin 3) := Fin n ⊕ Aux E c

variable {E : Fin n → Fin n → Prop} {c : Fin n → Fin 3}

noncomputable instance : Fintype (Middle c) := Fintype.ofFinite _
noncomputable instance : Fintype (Edge E c) := Fintype.ofFinite _

def roleAxis (r : Fin 3) : Fin 7 := if r = 0 then 0 else if r = 1 then 2 else 5
def rolePhase (r : Fin 3) : Fin 3 := ⟨2-r.val, by omega⟩
def trackLen (r s : Fin 3) : ℕ := if r = 1 then 5 else if s = 1 then 1 else 6
def edgeLen (p : Edge E c) : ℕ := trackLen (c p.val.1) (c p.val.2)

def bumped (a : Fin 7) (k : ℕ) : Fin 7 :=
  ⟨(a.val+2*k)%7, Nat.mod_lt _ (by decide)⟩

def anchorAxis (k : Fin 5) : Fin 7 := if k = 4 then 4 else bumped 1 k.val

def shapeAxis : Shape E c → Fin 7
  | .inl u => roleAxis (c u)
  | .inr (.inl (_,k)) => anchorAxis k
  | .inr (.inr (p,k)) => bumped (roleAxis (c p.val.1)) (k.val+1)

def expose : Shape E c → Prop
  | .inl u => c u ≠ 1
  | .inr (.inl (_,k)) => k = 0 ∨ k = 4
  | .inr (.inr _) => False

def edgeNode (p : Edge E c) (k : ℕ) : Shape E c :=
  if k = 0 then .inl p.val.1
  else if k = edgeLen p then .inl p.val.2
  else .inr (.inr (p,⟨(k-1)%5, Nat.mod_lt _ (by decide)⟩))

def anchorNode (v : Middle c) (k : Fin 6) : Shape E c :=
  if k = 4 then .inl v.val else .inr (.inl (v,⟨if k = 5 then 4 else k.val%5, by
    split <;> omega⟩))

inductive Arrow : Shape E c → Shape E c → Prop
  | edge (p : Edge E c) (k : ℕ) (hk : k < edgeLen p) :
      Arrow (edgeNode p k) (edgeNode p (k+1))
  | anchor (v : Middle c) (k : Fin 5) :
      Arrow (anchorNode v k.castSucc) (anchorNode v k.succ)

theorem edge_len_pos (p : Edge E c) : 0 < edgeLen p := by
  unfold edgeLen trackLen
  split <;> try split
  all_goals omega

theorem edge_len_bound (p : Edge E c) : edgeLen p ≤ 6 := by
  unfold edgeLen trackLen
  split <;> try split
  all_goals omega

theorem edge_end_axis (r s : Fin 3) (h : r < s) :
    bumped (roleAxis r) (trackLen r s) = roleAxis s :=
  (by decide : ∀ r s : Fin 3, r < s →
    bumped (roleAxis r) (trackLen r s) = roleAxis s) r s h

theorem bumped_succ_gap (a : Fin 7) (k : ℕ) :
    gap (bumped a k) (bumped a (k+1)) := by
  unfold gap bumped
  simp only
  omega

theorem edge_node_axis (p : Edge E c) (k : ℕ) (hk : k ≤ edgeLen p) :
    shapeAxis (edgeNode p k) = bumped (roleAxis (c p.val.1)) k := by
  unfold edgeNode
  split
  · rename_i h
    subst k
    simp [shapeAxis,bumped, Nat.mod_eq_of_lt (roleAxis (c p.val.1)).isLt]
  · split
    · rename_i h
      subst k
      exact (edge_end_axis _ _ p.property.2).symm
    · rename_i h0 hL
      have hB := edge_len_bound p
      have hm : (k-1)%5 = k-1 := Nat.mod_eq_of_lt (by omega)
      have hK : k-1+1 = k := by omega
      change bumped (roleAxis (c p.val.1)) ((k-1)%5+1) = _
      rw [hm,hK]

def anchorLabel (k : Fin 6) : Fin 7 := if k = 4 then 2 else if k = 5 then 4 else bumped 1 k.val

theorem anchor_node_axis (v : Middle c) (k : Fin 6) :
    shapeAxis (anchorNode (E := E) v k) = anchorLabel k := by
  have hv := v.property
  unfold anchorNode anchorLabel
  split
  · simp [shapeAxis,hv,roleAxis]
  · split
    · change anchorAxis 4 = 4
      decide
    · rename_i h4 h5
      have hk : k.val < 4 := by
        have h4' : k.val ≠ 4 := fun h => h4 (Fin.ext h)
        have h5' : k.val ≠ 5 := fun h => h5 (Fin.ext h)
        omega
      have hm : k.val % 5 = k.val := Nat.mod_eq_of_lt (by omega)
      have hne : (⟨k.val, by omega⟩ : Fin 5) ≠ 4 := by
        intro he
        have hh := congrArg Fin.val he
        change k.val = 4 at hh
        omega
      simp [shapeAxis,anchorAxis,hne,hm]

theorem arrow_gap {a b : Shape E c} (h : Arrow a b) :
    gap (shapeAxis a) (shapeAxis b) := by
  cases h with
  | edge p k hk =>
    rw [edge_node_axis _ _ (by omega), edge_node_axis _ _ (by omega)]
    exact bumped_succ_gap _ _
  | anchor v k =>
    rw [anchor_node_axis, anchor_node_axis]
    exact (by decide : ∀ k : Fin 5, gap (anchorLabel k.castSucc) (anchorLabel k.succ)) k

theorem aux_bound : Fintype.card (Aux E c) ≤ 5*n + 5*n*n := by
  classical
  have hM : Fintype.card (Middle c) ≤ n := by
    simpa using (Fintype.card_le_of_injective
      (Subtype.val : Middle c → Fin n) Subtype.val_injective)
  have hE : Fintype.card (Edge E c) ≤ n*n := by
    simpa using (Fintype.card_le_of_injective
      (Subtype.val : Edge E c → Fin n × Fin n) Subtype.val_injective)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ n*5 + (n*n)*5 := Nat.add_le_add (Nat.mul_le_mul_right 5 hM) (Nat.mul_le_mul_right 5 hE)
    _ = _ := by ac_rfl

#print axioms edge_node_axis
#print axioms arrow_gap
#print axioms aux_bound

end Emergent.StructuralMethods.VertexCoverTransfer
