import Publication.StructuralRounding.Source.Methods40RationalChainStatement
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid

def seg (N : ℕ) (a b : ℤ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => a ≤ (i.val : ℤ) ∧ (i.val : ℤ) < b)

@[simp] theorem mem_seg {N : ℕ} {a b : ℤ} {i : Fin N} :
    i ∈ seg N a b ↔ a ≤ (i.val : ℤ) ∧ (i.val : ℤ) < b := by
  simp [seg]

theorem card_seg (N : ℕ) (a b : ℤ) :
    ((seg N a b).card : ℤ) = max 0 (min (N : ℤ) b - max 0 a) := by
  classical
  have he : (seg N a b).image Fin.val = Finset.Ico a.toNat (min N b.toNat) := by
    ext i
    simp only [Finset.mem_image,mem_seg,Finset.mem_Ico]
    constructor
    · rintro ⟨j,⟨ha,hb⟩,rfl⟩
      have hj := j.isLt
      omega
    · rintro ⟨ha,hb⟩
      have hi : i < N := by omega
      refine ⟨⟨i,hi⟩,⟨?_,?_⟩,rfl⟩
      · change a ≤ (i : ℤ); omega
      · change (i : ℤ) < b; omega
  have hcard := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at hcard
  omega

theorem card_bound {N : ℕ} (S : Finset (Fin N)) :
    (S.card : ℤ) ≤ N := by
  exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)

theorem bound_seg {N : ℕ} {S : Finset (Fin N)} {a b : ℤ}
    (h : S ⊆ seg N a b) : (S.card : ℤ) ≤ max 0 (min (N : ℤ) b - max 0 a) := by
  rw [← card_seg]
  exact_mod_cast Finset.card_le_card h

theorem bound_two {N : ℕ} {S : Finset (Fin N)} {a b c d : ℤ}
    (h : S ⊆ seg N a b ∪ seg N c d) :
    (S.card : ℤ) ≤
      max 0 (min (N : ℤ) b - max 0 a) + max 0 (min (N : ℤ) d - max 0 c) := by
  rw [← card_seg,← card_seg,← Int.natCast_add]
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid
