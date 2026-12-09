import Publication.StructuralRounding.Source.Methods41Grid
import Publication.StructuralRounding.Source.Methods41Mass

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid

variable {l k r N : ℕ}

/-- A pivot is deleted exactly when a pair of its eligible neighbors both survives. -/
def survivingPair (A : Attachments l k r) (M : ChainCore l k r → ℤ)
    (p : Fin (k+1)) (j : Fin 3 × Fin N) : Prop :=
  (∃ i y, A.enter i p ∧ A.exitTo p y ∧
    j ∉ leftDel N (M (left i)) ∧ j ∉ rightDel N (M (right y))) ∨
  (∃ i h, A.enter i p ∧ A.intoHinge p h ∧
    j ∉ leftDel N (M (left i)) ∧ j ∉ hingeDel N (M (hinge h))) ∨
  (∃ h i, A.outOfHinge h p ∧ A.exitTo p i ∧
    j ∉ hingeDel N (M (hinge h)) ∧ j ∉ rightDel N (M (right i)))

noncomputable def actualPivot (A : Attachments l k r) (M : ChainCore l k r → ℤ)
    (p : Fin (k+1)) : Finset (Fin 3 × Fin N) := by
  classical
  exact Finset.univ.filter (survivingPair A M p)

@[simp] theorem mem_actualPivot {A : Attachments l k r} {M : ChainCore l k r → ℤ}
    {p : Fin (k+1)} {j : Fin 3 × Fin N} :
    j ∈ actualPivot A M p ↔ survivingPair A M p j := by
  classical
  simp [actualPivot]

theorem actual_subset {A : Attachments l k r} {M : ChainCore l k r → ℤ}
    {p : Fin (k+1)} {L R : ℤ}
    (hL : ∀ i, A.enter i p → L ≤ M (left i))
    (hR : ∀ i, A.exitTo p i → R ≤ M (right i))
    (hO : ∀ h, A.intoHinge p h → (N : ℤ) ≤ L+M (hinge h)+M (pivot p))
    (hI : ∀ h, A.outOfHinge h p → (N : ℤ) ≤ M (hinge h)+R+M (pivot p)) :
    actualPivot (N := N) A M p ⊆ pivotDel N (N-2*L) (N-2*R) (2*M (pivot p)) := by
  intro j hj
  rcases mem_actualPivot.mp hj with ⟨i,y,hi,hy,ki,ky⟩ | ⟨i,h,hi,hh,ki,kh⟩ | ⟨h,i,hh,hi,kh,ki⟩
  · exact hit_lr (hL i hi) (hR y hy) ki ky
  · exact hit_lh (hL i hi) (hO h hh) ki kh
  · exact hit_hr (hR i hi) (hI h hh) kh ki

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid
