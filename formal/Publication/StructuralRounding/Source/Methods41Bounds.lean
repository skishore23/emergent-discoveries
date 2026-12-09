import Publication.StructuralRounding.Source.Methods41Intervals

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid

def wing (N : ℕ) (A B P : ℤ) : Finset (Fin N) :=
  (seg N (-2*A) (2*B) ∪ seg N (-2*A) (P-A)) ∪ seg N 0 (min (2*B) (P-B))

def shared (N : ℕ) (A B P : ℤ) : Finset (Fin N) :=
  (seg N 0 (min (2*A-N) (2*B-N)) ∪ seg N (2*(A-P)) (2*A-N)) ∪
    seg N (2*(B-P)) (2*B-N)

theorem wing_prefix (N : ℕ) (A B P : ℤ) :
    ((wing N A B P).card : ℤ) ≤ max (min (N : ℤ) (max 0 (2*B))) (max 0 (P-A)) := by
  have hs : wing N A B P ⊆ seg N 0 (max (min (N : ℤ) (max 0 (2*B))) (max 0 (P-A))) := by
    intro i hi
    have hb : (i.val : ℤ) < N := by exact_mod_cast i.isLt
    simp only [wing,Finset.mem_union,mem_seg] at hi
    simp only [mem_seg]
    rcases hi with ((h|h)|h) <;> omega
  have h := bound_seg hs
  omega

theorem shared_prefix (N : ℕ) (A B P : ℤ) :
    ((shared N A B P).card : ℤ) ≤ max 0 (max (2*A-N) (2*B-N)) := by
  have hs : shared N A B P ⊆ seg N 0 (max (2*A-N) (2*B-N)) := by
    intro i hi
    simp only [shared,Finset.mem_union,mem_seg] at hi
    simp only [mem_seg]
    rcases hi with ((h|h)|h) <;> omega
  have h := bound_seg hs
  omega

theorem shared_swap (N : ℕ) (A B P : ℤ) :
    shared N A B P = shared N B A P := by
  unfold shared
  rw [min_comm (2*A-N)]
  ac_rfl

theorem wing_if_low {N : ℕ} {A B P : ℤ} (hB : B ≤ 0) :
    ((wing N A B P).card : ℤ) ≤ max 0 (min (N : ℤ) (P-A) - max 0 (-2*A)) := by
  apply bound_seg
  intro i hi
  simp only [wing,Finset.mem_union,mem_seg] at hi
  simp only [mem_seg]
  rcases hi with ((h|h)|h)
  · omega
  · exact h
  · omega

theorem shared_if_low {N : ℕ} {A B P : ℤ} (hA : A ≤ 0) :
    ((shared N A B P).card : ℤ) ≤ max 0 (2*B-N-max 0 (2*(B-P))) := by
  have hs : shared N A B P ⊆ seg N (2*(B-P)) (2*B-N) := by
    intro i hi
    simp only [shared,Finset.mem_union,mem_seg] at hi
    simp only [mem_seg]
    rcases hi with ((h|h)|h)
    · omega
    · omega
    · exact h
  have h := bound_seg hs
  omega

theorem wing_split (N : ℕ) (A B P : ℤ) :
    ((wing N A B P).card : ℤ) ≤
      max 0 (min (N : ℤ) (max (2*B) (P-A)) - max 0 (-2*A)) +
      max 0 (min (N : ℤ) (min (2*B) (P-B))) := by
  have hs : wing N A B P ⊆ seg N (-2*A) (max (2*B) (P-A)) ∪ seg N 0 (min (2*B) (P-B)) := by
    intro i hi
    simp only [wing,Finset.mem_union,mem_seg] at hi
    simp only [Finset.mem_union,mem_seg]
    rcases hi with ((h|h)|h)
    · left; omega
    · left; omega
    · exact .inr h
  have h := bound_two hs
  omega


end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid
