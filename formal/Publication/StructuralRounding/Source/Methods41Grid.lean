import Publication.StructuralRounding.Source.Methods41Local

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid

def high (N : ℕ) (m : ℤ) := seg N 0 (4*m-2*N)
def middle (N : ℕ) (m : ℤ) := seg N (2*N-4*m) N
def steep (N : ℕ) (m : ℤ) := seg N (N-2*m) N
def shifted (N : ℕ) (m : ℤ) := seg N (N-4*m) N

def join {N : ℕ} (X Y Z : Finset (Fin N)) : Finset (Fin 3 × Fin N) :=
  (({0} : Finset (Fin 3)).product X ∪ ({1} : Finset (Fin 3)).product Y) ∪
  ({2} : Finset (Fin 3)).product Z

theorem card_join {N : ℕ} (X Y Z : Finset (Fin N)) :
    (join X Y Z).card = X.card + Y.card + Z.card := by
  unfold join
  have h01 : Disjoint (({0} : Finset (Fin 3)).product X)
      (({1} : Finset (Fin 3)).product Y) := by
    rw [Finset.disjoint_left]
    rintro ⟨j,i⟩ hj hk
    simp at hj hk
    omega
  have h02 : Disjoint
      (({0} : Finset (Fin 3)).product X ∪ ({1} : Finset (Fin 3)).product Y)
      (({2} : Finset (Fin 3)).product Z) := by
    rw [Finset.disjoint_left]
    rintro ⟨j,i⟩ hj hk
    simp at hj hk
    rcases hj with h | h <;> omega
  rw [Finset.card_union_of_disjoint h02,Finset.card_union_of_disjoint h01]
  simp

def leftDel (N : ℕ) (m : ℤ) := join (high N m) (middle N m) (shifted N m)
def rightDel (N : ℕ) (m : ℤ) := join (middle N m) (high N m) (shifted N m)
def hingeDel (N : ℕ) (m : ℤ) := join (steep N m) (steep N m) (high N m)
def pivotDel (N : ℕ) (A B P : ℤ) := join (wing N A B P) (wing N B A P) (shared N A B P)

theorem cap_left {N : ℕ} {m : ℤ} (hm : 0 ≤ m) : ((leftDel N m).card : ℤ) ≤ 4*m := by
  simp only [leftDel,card_join,Int.natCast_add,high,middle,shifted,card_seg]
  omega

theorem cap_right {N : ℕ} {m : ℤ} (hm : 0 ≤ m) : ((rightDel N m).card : ℤ) ≤ 4*m := by
  simpa [rightDel,leftDel,card_join,add_comm ((middle N m).card)] using cap_left (N := N) hm

theorem cap_hinge {N : ℕ} {m : ℤ} (hm : 0 ≤ m) : ((hingeDel N m).card : ℤ) ≤ 4*m := by
  simp only [hingeDel,card_join,Int.natCast_add,high,steep,card_seg]
  omega

theorem cap_pivot (N : ℕ) (A B P : ℤ) (ha : A ≤ N) (hb : B ≤ N)
    (hp : 0 ≤ P) (hab : A+B ≤ P) : ((pivotDel N A B P).card : ℤ) ≤ 2*P := by
  simpa only [pivotDel,card_join,Int.natCast_add] using local_grid_bound N A B P ha hb hp hab

theorem hit_lr {N : ℕ} {L R x y P : ℤ} (hl : L ≤ x) (hr : R ≤ y)
    {j : Fin 3 × Fin N} (hx : j ∉ leftDel N x) (hy : j ∉ rightDel N y) :
    j ∈ pivotDel N (N-2*L) (N-2*R) P := by
  rcases j with ⟨c,i⟩
  have hi : (i.val : ℤ) < N := by exact_mod_cast i.isLt
  have hz : 0 ≤ (i.val : ℤ) := by omega
  fin_cases c <;>
    simp [leftDel,rightDel,pivotDel,join,high,middle,shifted,wing,shared] at hx hy ⊢ <;> omega

theorem hit_lh {N : ℕ} {L R x y p : ℤ} (hl : L ≤ x) (hf : N ≤ L+y+p)
    {j : Fin 3 × Fin N} (hx : j ∉ leftDel N x) (hy : j ∉ hingeDel N y) :
    j ∈ pivotDel N (N-2*L) (N-2*R) (2*p) := by
  rcases j with ⟨c,i⟩
  have hi : (i.val : ℤ) < N := by exact_mod_cast i.isLt
  have hz : 0 ≤ (i.val : ℤ) := by omega
  fin_cases c <;>
    simp [leftDel,hingeDel,pivotDel,join,high,middle,steep,shifted,wing,shared] at hx hy ⊢ <;> omega

theorem hit_hr {N : ℕ} {L R x y p : ℤ} (hr : R ≤ y) (hf : N ≤ x+R+p)
    {j : Fin 3 × Fin N} (hx : j ∉ hingeDel N x) (hy : j ∉ rightDel N y) :
    j ∈ pivotDel N (N-2*L) (N-2*R) (2*p) := by
  rcases j with ⟨c,i⟩
  have hi : (i.val : ℤ) < N := by exact_mod_cast i.isLt
  have hz : 0 ≤ (i.val : ℤ) := by omega
  fin_cases c <;>
    simp [rightDel,hingeDel,pivotDel,join,high,middle,steep,shifted,wing,shared] at hx hy ⊢ <;> omega

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid
