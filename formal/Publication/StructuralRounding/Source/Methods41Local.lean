import Publication.StructuralRounding.Source.Methods41Bounds

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid

theorem local_positive_ordered {N : ℕ} {A B P : ℤ}
    (hb : 0 ≤ B) (hab : B ≤ A) (ha : A ≤ N) (hp : A+B ≤ P) :
    ((wing N A B P).card : ℤ) + (wing N B A P).card + (shared N A B P).card ≤ 2*P := by
  have h₁ := wing_prefix N A B P
  have h₂ := wing_prefix N B A P
  have h₃ := shared_prefix N A B P
  omega

theorem local_negative {N : ℕ} {A B P : ℤ} (ha : A ≤ 0) (hb : B ≤ 0) (hp : 0 ≤ P) :
    ((wing N A B P).card : ℤ) + (wing N B A P).card + (shared N A B P).card ≤ 2*P := by
  have h₁ := wing_if_low (N := N) (A := A) (P := P) hb
  have h₂ := wing_if_low (N := N) (A := B) (P := P) ha
  have h₃ := shared_prefix N A B P
  omega

theorem local_mixed {N : ℕ} {A B P : ℤ} (ha : A ≤ 0) (hb : 0 ≤ B)
    (hp : 0 ≤ P) (hab : A+B ≤ P) :
    ((wing N A B P).card : ℤ) + (wing N B A P).card + (shared N A B P).card ≤ 2*P := by
  have hR := wing_if_low (N := N) (A := B) (P := P) ha
  have hH := shared_if_low (N := N) (B := B) (P := P) ha
  have hL := wing_split N A B P
  have whole := card_bound (wing N A B P)
  by_cases hbp : B ≤ P
  · have hr : ((wing N B A P).card : ℤ) ≤ P-B := by
      clear hH hL whole
      omega
    by_cases hBN : 2*B ≤ N
    · have hh : ((shared N A B P).card : ℤ) ≤ 0 := by
        clear hR hL whole
        omega
      by_cases hd : -A ≤ B
      · have hl : ((wing N A B P).card : ℤ) ≤ P+B := by
          clear hR hH hL whole hr hh
          have h := bound_seg (S := wing N A B P) (a := 0) (b := P+B) (by
            intro i hi
            simp only [wing,Finset.mem_union,mem_seg] at hi
            simp only [mem_seg]
            rcases hi with ((h|h)|h) <;> omega)
          omega
        clear hR hH hL
        omega
      · have hl : ((wing N A B P).card : ℤ) ≤ P+B := by
          clear hR hH whole hr hh
          have hpart : max 0 (min (N : ℤ) (max (2*B) (P-A)) - max 0 (-2*A)) ≤ P-B := by
            clear hL
            omega
          have hpre : max 0 (min (N : ℤ) (min (2*B) (P-B))) ≤ 2*B := by
            clear hL hpart
            omega
          have hsum := add_le_add hpart hpre
          clear hpart hpre
          exact hL.trans (hsum.trans_eq (by omega))
        clear hR hH hL
        omega
    · have hh : ((shared N A B P).card : ℤ) ≤ 2*B-N := by
        clear hR hL whole hr
        omega
      clear hR hH hL
      omega
  · have hr : ((wing N B A P).card : ℤ) ≤ 0 := by
      clear hH hL whole
      omega
    have hh : ((shared N A B P).card : ℤ) ≤ max 0 (2*P-N) := by
      clear hR hL whole hr
      omega
    by_cases hPN : (N : ℤ) ≤ 2*P
    · clear hR hH hL
      omega
    · have hl : ((wing N A B P).card : ℤ) ≤ 2*P := by
        clear hR hH whole hr hh
        rw [min_eq_right (by omega : P-B ≤ 2*B)] at hL
        have hpre : max 0 (min (N : ℤ) (P-B)) = 0 := by
          clear hL
          omega
        rw [hpre, add_zero] at hL
        omega
      clear hR hH hL
      omega

theorem local_grid_bound (N : ℕ) (A B P : ℤ) (ha : A ≤ N) (hb : B ≤ N)
    (hp : 0 ≤ P) (hab : A+B ≤ P) :
    ((wing N A B P).card : ℤ) + (wing N B A P).card + (shared N A B P).card ≤ 2*P := by
  have swap :
      (((wing N B A P).card : ℤ) + (wing N A B P).card + (shared N B A P).card ≤ 2*P) →
      (((wing N A B P).card : ℤ) + (wing N B A P).card + (shared N A B P).card ≤ 2*P) := by
    rw [shared_swap N B A P,add_comm ((wing N B A P).card : ℤ)]
    exact id
  by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B
  · by_cases h : B ≤ A
    · exact local_positive_ordered hB h ha hab
    · exact swap (local_positive_ordered hA (by omega) hb (by omega))
  · exact swap (local_mixed (by omega) hA hp (by omega))
  · exact local_mixed (by omega) hB hp hab
  · exact local_negative (by omega) (by omega) hp

#print axioms local_grid_bound

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.RationalGrid
