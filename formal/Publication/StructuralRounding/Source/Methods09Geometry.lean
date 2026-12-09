import Publication.StructuralRounding.Source.Methods08VertexCoverStatement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

namespace Emergent.StructuralMethods.VertexCoverTransfer

local instance (a b : Fin 7) : Decidable (near a b) := by
  unfold near
  infer_instance

variable {N : ℕ}
variable (L : Fin N → Fin N → Prop)
variable (S : Fin N → Prop)

private abbrev Nonlink (L : Fin N → Fin N → Prop) :=
  {p : Fin N × Fin N // p.1 ≠ p.2 ∧ ¬ L p.1 p.2}

private def mark (p : Nonlink L) (a : Fin N) : Fin 7 :=
  if a = p.val.1 then 0 else if a = p.val.2 then 2 else 1

private theorem mark_near {a a' : Fin N} (sym : ∀ i j, L i j ↔ L j i) (h : L a a') (p : Nonlink L) :
    near (mark L p a) (mark L p a') := by
  have hsep := p.property.2
  have hsep' : ¬ L p.val.2 p.val.1 := fun hh => hsep ((sym _ _).mpr hh)
  unfold mark
  split
  · rename_i ha
    split
    · decide
    · split
      · rename_i hb'
        exact (hsep (by simpa only [ha,hb'] using h)).elim
      · decide
  · split
    · rename_i hb
      split
      · rename_i ha'
        exact (hsep' (by simpa only [hb,ha'] using h)).elim
      · split <;> decide
    · split
      · decide
      · split <;> decide

private abbrev Coord (L : Fin N → Fin N → Prop) := Nonlink L ⊕ Fin N

private noncomputable instance (L : Fin N → Fin N → Prop) : Fintype (Nonlink L) :=
  Fintype.ofFinite _

noncomputable def dim (L : Fin N → Fin N → Prop) : ℕ := by
  classical
  exact Fintype.card (Coord L)

private noncomputable def coords (L : Fin N → Fin N → Prop) : Fin (dim L) ≃ Coord L := by
  classical
  exact (Fintype.equivFin (Coord L)).symm

noncomputable def transverse (a : Fin N) (h : Fin (dim L)) : Fin 7 :=
  match coords L h with
  | .inl p => mark L p a
  | .inr c => if a = c then 0 else 1

private noncomputable def queryTransverse (h : Fin (dim L)) : Fin 7 :=
  by
    classical
    exact match coords L h with
    | .inl _ => 1
    | .inr c => if S c then 1 else 2

noncomputable def outside : Fin (dim L+1) → Fin 7 :=
  Fin.cons 0 (queryTransverse L S)

theorem exact_transverse (sym : ∀ i j, L i j ↔ L j i) (a a' : Fin N) (hne : a ≠ a') :
    (∀ h, near (transverse L a h) (transverse L a' h)) ↔ L a a' := by
  classical
  constructor
  · intro h
    by_contra hn
    let p : Nonlink L := ⟨(a,a'),hne,hn⟩
    have hh := h ((coords L).symm (.inl p))
    have hf : ¬ near (0 : Fin 7) 2 := by decide
    exact hf (by simpa [transverse,mark,p,hne.symm] using hh)
  · intro h t
    unfold transverse
    split
    · exact mark_near L sym h _
    · split <;> split <;> decide

theorem exact_selector (a : Fin N) :
    (∀ h, near (transverse L a h) (queryTransverse L S h)) ↔ S a := by
  classical
  constructor
  · intro h
    have hh := h ((coords L).symm (.inr a))
    by_contra hn
    have hf : ¬ near (0 : Fin 7) 2 := by decide
    exact hf (by simpa [transverse,queryTransverse,hn] using hh)
  · intro ha h
    unfold transverse queryTransverse
    split
    · unfold mark
      split
      · decide
      · split <;> decide
    · rename_i c _
      by_cases he : a = c
      · subst c
        simp only [ite_true, ha]
        decide
      · rw [ite_eq_right he]
        split <;> decide


noncomputable def words (a : Fin N → Fin 7) (i : Fin N) : Word (dim L) :=
  Fin.cons (a i) (transverse L i)

def gap (a b : Fin 7) : Prop := (b.val + 7 - a.val) % 7 = 2

local instance (a b : Fin 7) : Decidable (gap a b) := by
  unfold gap
  infer_instance

def moved (a : Fin 7) (s : Fin 3) : Fin 7 :=
  ⟨(a.val+s.val)%7, Nat.mod_lt _ (by decide)⟩

theorem gap_order (a b : Fin 7) (s t : Fin 3) (h : gap a b) :
    ¬ near (moved a s) (moved b t) ↔ s ≤ t :=
  (by decide : ∀ (a b : Fin 7) (s t : Fin 3), gap a b →
    (¬ near (moved a s) (moved b t) ↔ s ≤ t)) a b s t h

theorem gap_apart (a b : Fin 7) (h : gap a b) : ¬ near a b :=
  (by decide : ∀ a b : Fin 7, gap a b → ¬ near a b) a b h

theorem near_swap (a b : Fin 7) : near a b ↔ near b a := or_comm

theorem dimension_bound : dim L ≤ N*N+N := by
  classical
  unfold dim
  rw [Fintype.card_sum]
  have hc : Fintype.card (Nonlink L) ≤ Fintype.card (Fin N × Fin N) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.add_le_add_iff_right] using
    Nat.add_le_add_right hc N

theorem word_pair (a : Fin N → Fin 7) (sym : ∀ i j, L i j ↔ L j i)
    {i j : Fin N} (hne : i ≠ j) (s t : Fin 3) :
    apart (shift (words L a i) s) (shift (words L a j) t) ↔
      ¬ L i j ∨ ¬ near (moved (a i) s) (moved (a j) t) := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    refine Fin.cases (fun hz => Or.inr hz) (fun r hr => Or.inl ?_) k hk
    exact fun h => hr ((exact_transverse L sym i j hne).mpr h r)
  · rintro (h | h)
    · obtain ⟨k,hk⟩ := not_forall.mp (fun ht => h ((exact_transverse L sym i j hne).mp ht))
      exact ⟨k.succ,hk⟩
    · exact ⟨0,h⟩

theorem outside_pair (a : Fin N → Fin 7) (i : Fin N) (s : Fin 3) :
    apart (shift (words L a i) s) (outside L S) ↔
      ¬ S i ∨ ¬ near (moved (a i) s) 0 := by
  classical
  constructor
  · rintro ⟨k,hk⟩
    refine Fin.cases (fun hz => Or.inr hz) (fun r hr => Or.inl ?_) k hk
    exact fun h => hr ((exact_selector L S i).mpr h r)
  · rintro (h | h)
    · obtain ⟨k,hk⟩ := not_forall.mp (fun ht => h ((exact_selector L S i).mp ht))
      exact ⟨k.succ,hk⟩
    · exact ⟨0,h⟩

theorem outside_distinct (a : Fin N → Fin 7) (i : Fin N) (s : Fin 3) :
    outside L S ≠ shift (words L a i) s := by
  classical
  intro h
  have hh := congrFun h ((coords L).symm (.inr i)).succ
  change queryTransverse L S ((coords L).symm (.inr i)) =
    transverse L i ((coords L).symm (.inr i)) at hh
  by_cases hs : S i <;> simp [queryTransverse,transverse,hs] at hh

#print axioms gap_order
#print axioms dimension_bound
#print axioms word_pair
#print axioms outside_pair
#print axioms outside_distinct
end Emergent.StructuralMethods.VertexCoverTransfer

