import OneCoordinateSpec
import Mathlib.Tactic

namespace OneCoordinate

private noncomputable def wrap (x y : ℝ) : ℤ :=
  if y < x then 1 else 0

private theorem forward_step (x y : ℝ)
    (hlo : (2 : ℝ)/5 < |x-y|) (hhi : |x-y| < (3 : ℝ)/5) :
    (2 : ℝ)/5 < y-x+(wrap x y : ℝ) ∧ y-x+(wrap x y : ℝ) < (3 : ℝ)/5 := by
  by_cases h : y < x
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hlo hhi
    simp [wrap,h]
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))] at hlo hhi
    simp [wrap,h]
    constructor <;> linarith

theorem no_strict_five_cycle (a b c d e : ℝ)
    (hab : (2 : ℝ)/5 < |a-b| ∧ |a-b| < (3 : ℝ)/5)
    (hbc : (2 : ℝ)/5 < |b-c| ∧ |b-c| < (3 : ℝ)/5)
    (hcd : (2 : ℝ)/5 < |c-d| ∧ |c-d| < (3 : ℝ)/5)
    (hde : (2 : ℝ)/5 < |d-e| ∧ |d-e| < (3 : ℝ)/5)
    (hea : (2 : ℝ)/5 < |e-a| ∧ |e-a| < (3 : ℝ)/5) : False := by
  obtain ⟨h1,h1'⟩ := forward_step a b hab.1 hab.2
  obtain ⟨h2,h2'⟩ := forward_step b c hbc.1 hbc.2
  obtain ⟨h3,h3'⟩ := forward_step c d hcd.1 hcd.2
  obtain ⟨h4,h4'⟩ := forward_step d e hde.1 hde.2
  obtain ⟨h5,h5'⟩ := forward_step e a hea.1 hea.2
  let m := wrap a b + wrap b c + wrap c d + wrap d e + wrap e a
  have h : (2 : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
  have h' : (m : ℝ) < 3 := by dsimp [m]; push_cast; linarith
  have hm : (2 : ℤ) < m := by exact_mod_cast h
  have hm' : m < (3 : ℤ) := by exact_mod_cast h'
  omega

theorem omits_label {n : ℕ} {D : Finset (Word n)} {f : ↥D → ℝ}
    (hf : StrictChart D f) (i : Fin n) : ∃ o : Fin 5, ∀ x : ↥D, x.val i ≠ o := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x0,h0⟩ := h 0
  obtain ⟨x1,h1⟩ := h 1
  obtain ⟨x2,h2⟩ := h 2
  obtain ⟨x3,h3⟩ := h 3
  obtain ⟨x4,h4⟩ := h 4
  exact no_strict_five_cycle (f x0) (f x2) (f x4) (f x1) (f x3)
    (hf.2 _ _ ⟨i, by rw [h0,h2]; decide⟩)
    (hf.2 _ _ ⟨i, by rw [h2,h4]; decide⟩)
    (hf.2 _ _ ⟨i, by rw [h4,h1]; decide⟩)
    (hf.2 _ _ ⟨i, by rw [h1,h3]; decide⟩)
    (hf.2 _ _ ⟨i, by rw [h3,h0]; decide⟩)

noncomputable def bin (x : ℝ) (hx : 0 ≤ x ∧ x < 1) : Fin 5 :=
  ⟨(⌊5*x⌋ : ℤ).toNat, by
    have h : ⌊5*x⌋ < (5 : ℤ) := Int.floor_lt.mpr (by norm_num; linarith [hx.2])
    omega⟩

theorem bin_bounds (x : ℝ) (hx : 0 ≤ x ∧ x < 1) :
    ((bin x hx).val : ℝ) ≤ 5*x ∧ 5*x < (bin x hx).val + 1 := by
  have h0 : (0 : ℤ) ≤ ⌊5*x⌋ := Int.le_floor.mpr (by push_cast; linarith [hx.1])
  have he : ((bin x hx).val : ℝ) = (⌊5*x⌋ : ℤ) := by
    change ((⌊5*x⌋ : ℤ).toNat : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [he]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

def adjacentBins (j k : Fin 5) : Prop := k = j ∨ k = j+1

theorem bins_not_separated (j : Fin 5) (x y : ℝ)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hbx : adjacentBins j (bin x hx)) (hby : adjacentBins j (bin y hy)) :
    ¬ ((2 : ℝ)/5 < |x-y| ∧ |x-y| < (3 : ℝ)/5) := by
  obtain ⟨xl,xh⟩ := bin_bounds x hx
  obtain ⟨yl,yh⟩ := bin_bounds y hy
  unfold adjacentBins at hbx hby
  rcases hbx with hbx | hbx <;> rcases hby with hby | hby <;>
    rw [hbx] at xl xh <;> rw [hby] at yl yh <;>
    fin_cases j <;> norm_num at xl xh yl yh <;> intro hs <;>
    rcases abs_cases (x-y) with ⟨he,_⟩ | ⟨he,_⟩ <;> rw [he] at hs <;>
    linarith [hs.1,hs.2]

end OneCoordinate
