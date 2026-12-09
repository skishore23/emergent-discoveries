import OneCoordinateSpec
import Mathlib.Tactic

open Finset

namespace OneCoordinate

abbrev PathWord (n : ℕ) := Fin n → ℕ
abbrev Anchor (n : ℕ) := Fin n → Fin 3

def window (a : Fin 3) : Finset ℕ := {a.val, a.val+1}

theorem mem_window {a : Fin 3} {x : ℕ} : x ∈ window a ↔ a.val ≤ x ∧ x ≤ a.val+1 := by
  simp [window]
  omega

@[simp] theorem window_card (a : Fin 3) : (window a).card = 2 := by
  rw [window,card_insert_of_notMem]
  · simp
  · simp

def box {n : ℕ} (a : Anchor n) : Finset (PathWord n) :=
  Fintype.piFinset (fun i => window (a i))

theorem mem_box {n : ℕ} {a : Anchor n} {x : PathWord n} :
    x ∈ box a ↔ ∀ i, x i ∈ window (a i) := Fintype.mem_piFinset

theorem box_card {n : ℕ} (a : Anchor n) : (box a).card = 2^n := by
  simp [box,Fintype.card_piFinset]

theorem compatible_coord {a b : Fin 3} {x : ℕ} (ha : x ∈ window a) (hb : x ∈ window b) :
    a.val ≤ b.val+1 ∧ b.val ≤ a.val+1 := by
  have h := mem_window.mp ha
  have h' := mem_window.mp hb
  omega

theorem different_window_unique {a b : Fin 3} (hne : a ≠ b) {x y : ℕ}
    (hxa : x ∈ window a) (hxb : x ∈ window b) (hya : y ∈ window a) (hyb : y ∈ window b) :
    x = y := by
  have hd : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have ha := mem_window.mp hxa
  have hb := mem_window.mp hxb
  have ha' := mem_window.mp hya
  have hb' := mem_window.mp hyb
  omega

def pinBox {n : ℕ} (a : Anchor n) (S : Finset (Fin n)) (p : PathWord n) : Finset (PathWord n) :=
  Fintype.piFinset fun i => if i ∈ S then {p i} else window (a i)

theorem mem_pinBox {n : ℕ} {a : Anchor n} {S : Finset (Fin n)} {p x : PathWord n} :
    x ∈ pinBox a S p ↔ (∀ i ∈ S, x i = p i) ∧ (∀ i ∉ S, x i ∈ window (a i)) := by
  unfold pinBox
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  · intro h i
    by_cases hi : i∈S
    · simpa [hi] using h.1 i hi
    · simpa [hi] using h.2 i hi

theorem pinBox_card_scaled {n : ℕ} (a : Anchor n) (S : Finset (Fin n)) (p : PathWord n) :
    2^S.card*(pinBox a S p).card = 2^n := by
  unfold pinBox
  rw [Fintype.card_piFinset]
  have h (i : Fin n) : (if i∈S then ({p i} : Finset ℕ) else window (a i)).card =
      if i∈S then 1 else 2 := by by_cases hi : i∈S <;> simp [hi]
  simp_rw [h]
  rw [prod_ite]
  simp only [prod_const,one_pow,one_mul]
  rw [← pow_add]
  congr 1
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => i∈S)
  have hs : univ.filter (fun i => i∈S) = S := by ext; simp
  rw [hs,card_univ,Fintype.card_fin] at he
  exact he

/-- Compatible boxes can fix every coordinate at which their anchors differ. -/
theorem inter_bound_for_pins {n : ℕ} (a b : Anchor n) (S : Finset (Fin n))
    (hd : ∀ i ∈ S, a i ≠ b i) :
    2^S.card*(box a ∩ box b).card ≤ 2^n := by
  by_cases he : (box a ∩ box b).Nonempty
  · obtain ⟨p,hp⟩ := he
    have hsub : box a ∩ box b ⊆ pinBox a S p := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      obtain ⟨ha',hb'⟩ := mem_inter.mp hp
      apply mem_pinBox.mpr
      exact ⟨fun i hi => different_window_unique (hd i hi)
        (mem_box.mp ha i) (mem_box.mp hb i) (mem_box.mp ha' i) (mem_box.mp hb' i),
        fun i _ => mem_box.mp ha i⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans_eq (pinBox_card_scaled a S p)
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
    exact Nat.zero_le _

theorem inter_bound_one {n : ℕ} (a b : Anchor n) (i : Fin n) (hi : a i ≠ b i) :
    2*(box a ∩ box b).card ≤ 2^n := by
  simpa using inter_bound_for_pins a b {i} (fun j hj => (mem_singleton.mp hj) ▸ hi)

theorem inter_bound_two {n : ℕ} (a b : Anchor n) {i j : Fin n} (hij : i ≠ j)
    (hi : a i ≠ b i) (hj : a j ≠ b j) :
    4*(box a ∩ box b).card ≤ 2^n := by
  have he := inter_bound_for_pins a b {i,j} (fun k hk => by
    rcases mem_insert.mp hk with h | h
    · subst k; exact hi
    · exact (mem_singleton.mp h) ▸ hj)
  simpa [hij] using he

private def other (a : Fin 3) (x : ℕ) : ℕ := if x = a.val then a.val+1 else a.val

private theorem other_mem (a : Fin 3) (x : ℕ) : other a x ∈ window a := by
  by_cases hx : x=a.val <;> simp [other,window,hx]

private theorem other_ne (a : Fin 3) (x : ℕ) : other a x ≠ x := by
  by_cases hx : x=a.val
  · simp [other,hx]
  · simp [other,hx,Ne.symm hx]

/-- Two intersections through a shared box lose at least one quarter of that box
when the respective changes occur at different coordinates. -/
theorem grouped_bound {n : ℕ} (a b c : Anchor n) {i j : Fin n} (hij : i ≠ j)
    (hi : a i ≠ b i) (hj : b j ≠ c j) :
    4*((box a ∩ box b) ∪ (box b ∩ box c)).card ≤ 3*2^n := by
  by_cases hab : (box a ∩ box b).Nonempty
  · by_cases hbc : (box b ∩ box c).Nonempty
    · obtain ⟨x,hx⟩ := hab
      obtain ⟨y,hy⟩ := hbc
      let p : PathWord n := fun k => if k=i then other (b i) (x i) else other (b j) (y j)
      let R := pinBox b {i,j} p
      let U := (box a ∩ box b) ∪ (box b ∩ box c)
      have hU : U ⊆ box b := by
        intro z hz
        exact (mem_union.mp hz).elim (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).1)
      have hR : R ⊆ box b := by
        intro z hz
        apply mem_box.mpr
        intro k
        obtain ⟨h1,h2⟩ := mem_pinBox.mp hz
        by_cases hk : k ∈ ({i,j}:Finset (Fin n))
        · rw [h1 k hk]
          rcases mem_insert.mp hk with he | he
          · subst k; simpa [p] using other_mem (b i) (x i)
          · have he' := mem_singleton.mp he
            subst k
            simpa [p,Ne.symm hij] using other_mem (b j) (y j)
        · exact h2 k hk
      have hdis : Disjoint U R := by
        apply disjoint_left.mpr
        intro z hz hr
        have hp := (mem_pinBox.mp hr).1
        rcases mem_union.mp hz with h | h
        · have he := different_window_unique hi (mem_box.mp (mem_inter.mp h).1 i)
            (mem_box.mp (mem_inter.mp h).2 i) (mem_box.mp (mem_inter.mp hx).1 i)
            (mem_box.mp (mem_inter.mp hx).2 i)
          have hn : z i = other (b i) (x i) := by simpa [p] using hp i (by simp)
          exact other_ne (b i) (x i) (hn.symm.trans he)
        · have he := different_window_unique hj (mem_box.mp (mem_inter.mp h).1 j)
            (mem_box.mp (mem_inter.mp h).2 j) (mem_box.mp (mem_inter.mp hy).1 j)
            (mem_box.mp (mem_inter.mp hy).2 j)
          have hn : z j = other (b j) (y j) := by simpa [p,Ne.symm hij] using hp j (by simp)
          exact other_ne (b j) (y j) (hn.symm.trans he)
      have hcard := card_le_card (union_subset hU hR)
      rw [card_union_of_disjoint hdis,box_card] at hcard
      have hRcard : 4*R.card = 2^n := by simpa [R,hij] using pinBox_card_scaled b {i,j} p
      change 4*U.card ≤ _
      omega
    · rw [not_nonempty_iff_eq_empty.mp hbc,union_empty]
      have hh := inter_bound_one a b i hi
      omega
  · rw [not_nonempty_iff_eq_empty.mp hab,empty_union]
    have hh := inter_bound_one b c j hj
    omega

end OneCoordinate
