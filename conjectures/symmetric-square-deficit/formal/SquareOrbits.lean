import SquareCounts

namespace SymmetricSquare

open Finset

variable {n : ℕ} (f : Fin n → Fin n → Fin n)

def swapCols (i : Quad n) : Quad n := (i.1,i.2.1,i.2.2.2,i.2.2.1)

def antiTranspose (i : Quad n) : Quad n := (i.2.2.2,i.2.2.1,i.2.1,i.1)

def transpose (i : Quad n) : Quad n := (i.2.2.1,i.2.2.2,i.1,i.2.1)

theorem card_mainDiag : (mainDiag f).card = (anti f).card := by
  apply card_nbij' swapCols swapCols
  · intro i hi
    simpa [swapCols, anti, opposite, mainDiag, interior, ne_comm] using hi
  · intro i hi
    simpa [swapCols, anti, opposite, mainDiag, interior, ne_comm] using hi
  · intro i _
    rfl
  · intro i _
    rfl

theorem fixed_anti_bound {s : Finset (Quad n)} (hs : s ⊆ interior n) :
    (s.filter fun i => antiTranspose i = i).card ≤ n * (n - 1) := by
  rw [← card_distinct_pair]
  apply card_le_card_of_injOn (fun i => (i.1,i.2.1))
  · intro i hi
    have hh := hs (mem_filter.mp hi).1
    simp [interior] at hh ⊢
    exact hh.1
  · rintro ⟨x,z,y,w⟩ hi ⟨x',z',y',w'⟩ hj hh
    have e1 := (mem_filter.mp hi).2
    have e2 := (mem_filter.mp hj).2
    simp [antiTranspose] at e1 e2 hh ⊢
    grind

theorem fixed_main_bound {s : Finset (Quad n)} (hs : s ⊆ interior n) :
    (s.filter fun i => transpose i = i).card ≤ n * (n - 1) := by
  rw [← card_distinct_pair]
  apply card_le_card_of_injOn (fun i => (i.1,i.2.1))
  · intro i hi
    have hh := hs (mem_filter.mp hi).1
    simp [interior] at hh ⊢
    exact hh.1
  · rintro ⟨x,z,y,w⟩ hi ⟨x',z',y',w'⟩ hj hh
    have e1 := (mem_filter.mp hi).2
    have e2 := (mem_filter.mp hj).2
    simp [transpose] at e1 e2 hh ⊢
    grind

theorem orbit_anti (symm : ∀ x y, f x y = f y x) :
    2 * (((anti f \ mainDiag f).image (orderedOutput f)).card) ≤
      (anti f \ mainDiag f).card + n * (n - 1) := by
  apply (orbit_image (orderedOutput f) (anti f \ mainDiag f) antiTranspose
    (fun _ => rfl) ?_ ?_).trans
    (Nat.add_le_add_left (fixed_anti_bound (fun _ hi =>
      (mem_inter.mp (mem_sdiff.mp hi).1).1)) _)
  · rintro ⟨x,z,y,w⟩ hi
    simp [anti, mainDiag, opposite, interior, antiTranspose] at hi ⊢
    rw [symm w z, symm y x, symm w x, symm y z]
    tauto
  · rintro ⟨x,z,y,w⟩ hi
    have he := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hi).1).2).2
    simp [orderedOutput, antiTranspose, symm w z, symm w x, symm y z, symm y x, he]

theorem orbit_main (symm : ∀ x y, f x y = f y x) :
    2 * (((mainDiag f \ anti f).image (orderedOutput f)).card) ≤
      (mainDiag f \ anti f).card + n * (n - 1) := by
  apply (orbit_image (orderedOutput f) (mainDiag f \ anti f) transpose
    (fun _ => rfl) ?_ ?_).trans
    (Nat.add_le_add_left (fixed_main_bound (fun _ hi =>
      (mem_filter.mp (mem_sdiff.mp hi).1).1)) _)
  · rintro ⟨x,z,y,w⟩ hi
    simp [anti, mainDiag, opposite, interior, transpose] at hi ⊢
    rw [symm y z, symm w x, symm y x, symm w z]
    tauto
  · rintro ⟨x,z,y,w⟩ hi
    have he := (mem_filter.mp (mem_sdiff.mp hi).1).2
    simp [orderedOutput, transpose, symm y x, symm y z, symm w x, symm w z, he]

theorem inter_image_le : (((anti f ∩ mainDiag f).image (orderedOutput f)).card) ≤ n ^ 2 := by
  let g := fun p : Cell n => (p.1,p.2,p.2,p.1)
  have h : (anti f ∩ mainDiag f).image (orderedOutput f) ⊆ univ.image g := by
    intro p hp
    obtain ⟨⟨x,z,y,w⟩, hi, rfl⟩ := mem_image.mp hp
    have h1 := (mem_filter.mp (mem_inter.mp (mem_inter.mp hi).1).2).2
    have h2 := (mem_filter.mp (mem_inter.mp hi).2).2
    exact mem_image.mpr ⟨(f x y, f x w), mem_univ _, by simp [g, orderedOutput, h1,h2]⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [Cell, Fintype.card_prod, pow_two]))

theorem interior_excess (symm : ∀ x y, f x y = f y x) (hn : 1 ≤ n) :
    (anti f).card - 2 * (n : ℤ) ^ 2 + n ≤ excess (orderedOutput f) (interior n) := by
  let a := anti f
  let b := mainDiag f
  let j := a ∩ b
  let u := a \ b
  let v := b \ a
  have hduv : Disjoint u v := disjoint_left.mpr fun _ hu hv =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  have hdj : Disjoint (u ∪ v) j := disjoint_left.mpr fun _ huv hj =>
    (mem_union.mp huv).elim (fun hu => (mem_sdiff.mp hu).2 (mem_inter.mp hj).2)
      (fun hv => (mem_sdiff.mp hv).2 (mem_inter.mp hj).1)
  have hsub : u ∪ v ∪ j ⊆ interior n := by
    intro i hi
    rcases mem_union.mp hi with huv | hj
    · exact (mem_union.mp huv).elim
        (fun hu => (mem_inter.mp (mem_sdiff.mp hu).1).1)
        (fun hv => (mem_filter.mp (mem_sdiff.mp hv).1).1)
    · exact (mem_inter.mp (mem_inter.mp hj).1).1
  have h1 := excess_union (orderedOutput f) hduv
  have h2 := excess_union (orderedOutput f) hdj
  have h3 := excess_mono (orderedOutput f) hsub
  have h4 : u.card + j.card = a.card := card_sdiff_add_card_inter _ _
  have h5 : v.card + j.card = b.card := by
    rw [show j = b ∩ a by exact inter_comm _ _]
    exact card_sdiff_add_card_inter _ _
  have he : a.card = b.card := (card_mainDiag f).symm
  have h6 : 2 * (u.image (orderedOutput f)).card ≤ u.card + n * (n - 1) := orbit_anti f symm
  have h7 : 2 * (v.image (orderedOutput f)).card ≤ v.card + n * (n - 1) := orbit_main f symm
  have h8 : (j.image (orderedOutput f)).card ≤ n ^ 2 := inter_image_le f
  have h9 : (↑(n * (n - 1)) : ℤ) = (n : ℤ) ^ 2 - n := by
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    ring
  change (a.card : ℤ) - 2 * (n : ℤ) ^ 2 + n ≤ _
  unfold excess at *
  have h6' : 2 * ((u.image (orderedOutput f)).card : ℤ) ≤
      u.card + (↑(n * (n - 1)) : ℤ) := by exact_mod_cast h6
  have h7' : 2 * ((v.image (orderedOutput f)).card : ℤ) ≤
      v.card + (↑(n * (n - 1)) : ℤ) := by exact_mod_cast h7
  have h8' : ((j.image (orderedOutput f)).card : ℤ) ≤ (n : ℤ) ^ 2 := by
    exact_mod_cast h8
  rw [h9] at h6' h7'
  omega

end SymmetricSquare
