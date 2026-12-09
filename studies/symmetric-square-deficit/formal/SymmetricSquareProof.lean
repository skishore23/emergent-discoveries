import OppositeCount
import SquareOrbits
import Mathlib.Tactic.LinearCombination

namespace SymmetricSquare

open Finset

variable {n : ℕ} (f : Fin n → Fin n → Fin n)

theorem deficit_cast :
    (imageDeficit f : ℤ) = excess (orderedOutput f) univ := by
  have h := card_image_le (f := orderedOutput f) (s := univ)
  rw [card_quad] at h
  unfold imageDeficit excess
  rw [Nat.cast_sub h, card_quad]

theorem baseline (hn : 1 ≤ n) :
    excess (orderedOutput f) (interior n) ≤
      (imageDeficit f : ℤ) - (2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + n) := by
  have hd : Disjoint (interior n) (repeated n) := disjoint_left.mpr
    fun _ hi hr => (mem_sdiff.mp hr).2 hi
  have hu : interior n ∪ repeated n = univ := by simp [repeated]
  have hh := excess_union (orderedOutput f) hd
  rw [hu, ← deficit_cast f] at hh
  have hr : (repeated n).card + (interior n).card = n ^ 4 := by
    rw [← card_quad (n := n)]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have hr' : ((repeated n).card : ℤ) + ((interior n).card : ℤ) = (n : ℤ) ^ 4 := by
    exact_mod_cast hr
  have hI : ((interior n).card : ℤ) = ((n : ℤ) * (n - 1)) ^ 2 := by
    rw [card_interior, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [hI] at hr'
  have hm := card_union_add_card_inter (rowMark n) (colMark n)
  rw [marks_inter, card_diagMark, card_rowMark, card_colMark] at hm
  have hm' : (((rowMark n ∪ colMark n).card : ℤ) + n) =
      (n : ℤ) ^ 2 + (n : ℤ) ^ 2 := by exact_mod_cast hm
  have hi : (((repeated n).image (orderedOutput f)).card : ℤ) ≤
      ((rowMark n ∪ colMark n).card : ℤ) := by
    exact_mod_cast card_le_card (repeated_image_subset f)
  have hB : 2 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 + n ≤
      excess (orderedOutput f) (repeated n) := by
    unfold excess
    linear_combination hi - hr' + hm'
  omega

theorem symmetricSquare_deficit : DeficitBound := by
  intro n f symm
  by_cases hn : n ≤ 1
  · have hs : n = 0 ∨ n = 1 := by omega
    rcases hs with rfl | rfl
    · norm_num
    · norm_num
  have hpos : 1 ≤ n := by omega
  have hpos' : 0 < n := by omega
  let N : ℤ := n
  let B : ℤ := 2 * N ^ 3 - 3 * N ^ 2 + N
  let δ : ℤ := (imageDeficit f : ℤ) - B
  let R : ℤ := (rowRepeat f).card
  let C : ℤ := (colRepeat f).card
  have hbase : excess (orderedOutput f) (interior n) ≤ δ := baseline f hpos
  have htop : excess (orderedOutput f) (topWall f) ≤ δ :=
    (excess_mono _ (filter_subset _ _)).trans hbase
  have hleft : excess (orderedOutput f) (leftWall f) ≤ δ :=
    (excess_mono _ (filter_subset _ _)).trans hbase
  have htcard : ((topWall f).card : ℤ) = R * (N - 1) := by
    rw [card_topWall, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  have hlcard : ((leftWall f).card : ℤ) = C * (N - 1) := by
    rw [card_leftWall, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  have hti : (((topWall f).image (orderedOutput f)).card : ℤ) ≤ N ^ 3 := by
    unfold N
    exact_mod_cast topWall_image_le f
  have hli : (((leftWall f).image (orderedOutput f)).card : ℤ) ≤ N ^ 3 := by
    unfold N
    exact_mod_cast leftWall_image_le f
  have hR : R * (N - 1) ≤ N ^ 3 + δ := by
    unfold excess at htop
    rw [htcard] at htop
    omega
  have hC : C * (N - 1) ≤ N ^ 3 + δ := by
    unfold excess at hleft
    rw [hlcard] at hleft
    omega
  have ha : N ^ 3 ≤ ((anti f).card : ℤ) + R + C + N ^ 2 := by
    unfold N R C
    exact_mod_cast anti_lower f hpos'
  have horb : ((anti f).card : ℤ) - 2 * N ^ 2 + N ≤ δ :=
    (interior_excess f symm hpos).trans hbase
  have hd : N ^ 3 - 3 * N ^ 2 + N - R - C ≤ δ := by
    linear_combination ha + horb
  have hN : 0 ≤ N - 1 := by
    have hh : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hpos
    unfold N
    omega
  have hmul := mul_le_mul_of_nonneg_right hd hN
  have hh : N ^ 4 - 6 * N ^ 3 + 4 * N ^ 2 - N ≤ (N + 1) * δ := by
    linear_combination hmul + hR + hC
  have hf : 3 * N ^ 4 + 2 * N ^ 2 ≤ (N + 1) * (imageDeficit f : ℤ) + 7 * N ^ 3 := by
    unfold δ B at hh
    linear_combination hh
  unfold N at hf
  exact_mod_cast hf

end SymmetricSquare
