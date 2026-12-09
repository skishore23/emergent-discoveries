import QuadraticInverseSpec
import QuadraticWindowCount
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace QuadraticInverse.Bias
open ArbitraryAffine

abbrev Bilinear (p m n : ℕ) :=
  Word p m →ₗ[ZMod p] (Word p m →ₗ[ZMod p] Word p n)

def polar {p m n : ℕ} (Q : Bilinear p m n) (u : Word p m) :
    Word p m →ₗ[ZMod p] Word p n :=
  Q u + Q.flip u

theorem derivative {p m n : ℕ} (Q : Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n) (y u : Word p m) :
    (Q (y + u) (y + u) + M (y + u) + a) - (Q y y + M y + a) =
      polar Q u y + (Q u u + M u) := by
  simp only [map_add, LinearMap.add_apply, polar, LinearMap.flip_apply]
  abel

theorem window_pair_confusable {p q m n : ℕ} [NeZero p]
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ}
    (h : Preserves q b offset) (s : Word p m)
    (x y : Domain D) (hx : ∀ j, InWindow q (s j) (b x j))
    (hy : ∀ j, InWindow q (s j) (b y j)) :
    ∀ i, cyclicDistance (y.val i - x.val i) < q := by
  intro i
  by_contra! hi
  obtain ⟨j, hj⟩ := h.2 x y ⟨i, hi⟩
  exact window_not_separated (hx j) (hy j) (h.1 x j) (h.1 y j) hj

noncomputable def occupancy {p m : ℕ} (q : ℕ) (B : Finset (Word p m))
    (s : Word p m) : ℕ :=
  (restricted B (fun b => b) q s).card

/-- Count ordered bin pairs with their common window start. -/
theorem window_pairs_lower {p q m : ℕ} [NeZero p] (hq : q ≤ p)
    (B : Finset (Word p m)) :
    (B.card * q^m)^2 ≤ p^m * ∑ s : Word p m, (occupancy q B s)^2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ)
    (Finset.univ : Finset (Word p m)) (occupancy q B) (fun _ => 1)
  simpa [occupancy, sum_restricted_card hq B (fun x => x), ZMod.card, mul_comm] using h

noncomputable def noiseMultiplicity {p m : ℕ} [NeZero p] (q : ℕ) (u : Word p m) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Word p m =>
    ∀ j, InWindow q (s j) 0 ∧ InWindow q (s j) (u j)).card

noncomputable def binPairCount {p m : ℕ} [NeZero p]
    (B : Finset (Word p m)) (u : Word p m) : ℕ := by
  classical
  exact (Finset.univ.filter fun y => y ∈ B ∧ y + u ∈ B).card

/-- Exact regrouping by difference. The window multiplicity is independent of the base bin. -/
theorem window_pairs_by_difference {p m : ℕ} (q : ℕ) [NeZero p]
    (B : Finset (Word p m)) :
    (∑ s : Word p m, (occupancy q B s)^2) =
      ∑ u : Word p m, noiseMultiplicity q u * binPairCount B u := by
  classical
  let w (s y : Word p m) : ℕ := if y ∈ restricted B id q s then 1 else 0
  have hw (s : Word p m) : occupancy q B s = ∑ y : Word p m, w s y := by
    simp only [occupancy, w, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  simp_rw [hw, pow_two, Finset.sum_mul, Finset.mul_sum]
  have he (s y : Word p m) :
      (∑ z : Word p m, w s y * w s z) = ∑ u : Word p m, w s y * w s (y+u) :=
    (Equiv.sum_comp (Equiv.addLeft y) (fun z => w s y * w s z)).symm
  simp_rw [he]
  have hrotate (f : Word p m → Word p m → Word p m → ℕ) :
      (∑ s, ∑ y, ∑ u, f s y u) = ∑ u, ∑ y, ∑ s, f s y u := by
    calc
      _ = ∑ s, ∑ u, ∑ y, f s y u :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ u, ∑ s, ∑ y, f s y u := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hrotate]
  apply Finset.sum_congr rfl
  intro u _
  have hterm (y : Word p m) : (∑ s : Word p m, w s y * w s (y+u)) =
      (if y ∈ B ∧ y+u ∈ B then noiseMultiplicity q u else 0) := by
    rw [← Equiv.sum_comp (Equiv.addLeft y) (fun s => w s y * w s (y+u))]
    change (∑ s : Word p m, w (y+s) y * w (y+s) (y+u)) = _
    have hw₀ (s : Word p m) :
        y ∈ restricted B id q (y+s) ↔ y ∈ B ∧ ∀ j, InWindow q (s j) 0 := by
      simp [mem_restricted, InWindow, Pi.add_apply]
    have hw₁ (s : Word p m) :
        y+u ∈ restricted B id q (y+s) ↔ y+u ∈ B ∧ ∀ j, InWindow q (s j) (u j) := by
      simp [mem_restricted, InWindow, Pi.add_apply, add_sub_add_left_eq_sub]
    simp only [w, hw₀, hw₁]
    by_cases h : y ∈ B ∧ y+u ∈ B
    · rw [ite_eq_left h]
      simp only [h.1, h.2, true_and, noiseMultiplicity]
      have hc : (∑ s : Word p m, if ∀ j, InWindow q (s j) 0 ∧ InWindow q (s j) (u j)
          then (1 : ℕ) else 0) =
          (Finset.univ.filter fun s : Word p m =>
            ∀ j, InWindow q (s j) 0 ∧ InWindow q (s j) (u j)).card := Finset.sum_boole ..
      rw [← hc]
      apply Finset.sum_congr rfl
      intro s _
      simp only [forall_and]
      split_ifs <;> simp_all
    · push Not at h
      by_cases h' : y ∈ B
      · simp [h', h h']
      · simp [h']
  simp_rw [hterm]
  unfold binPairCount
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

theorem noiseMultiplicity_sum {p q m : ℕ} [NeZero p] (hq : q ≤ p) :
    ∑ u : Word p m, noiseMultiplicity q u = (q^m)^2 := by
  classical
  have occ (s : Word p m) : occupancy q (Finset.univ : Finset (Word p m)) s = q^m := by
    let S := restricted (Finset.univ : Finset (Word p m)) id q s
    let W := Finset.univ.filter (fun w : Word p m => ∀ j, InWindow q (w j) 0)
    have hc : W.card = q^m := by
      simpa [W] using productStarts_card hq (0 : Word p m)
    have hm (y : Word p m) : y ∈ S ↔ s-y ∈ W := by
      simp [S, W, mem_restricted, InWindow, Pi.sub_apply]
    let e : S ≃ W :=
      { toFun := fun y => ⟨s-y.val, (hm y.val).mp y.property⟩
        invFun := fun y => ⟨s-y.val, (hm (s-y.val)).mpr (by simp [y.property])⟩
        left_inv := fun y => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    change S.card = q^m
    simpa only [Fintype.card_coe, hc] using Fintype.card_congr e
  have hb (u : Word p m) : binPairCount Finset.univ u = p^m := by
    simp [binPairCount, ZMod.card]
  have he := window_pairs_by_difference q (Finset.univ : Finset (Word p m))
  simp_rw [occ, hb] at he
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at he
  have hc : Fintype.card (Word p m) = p^m := by simp [ZMod.card]
  rw [hc] at he
  change p^m * (q^m)^2 = (∑ i, noiseMultiplicity q i) * p^m at he
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos p) _)
    ((Nat.mul_comm _ _).trans he)).symm

theorem occupied_derivative_confusable {p q m n : ℕ} [NeZero p]
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ}
    (h : Preserves q b offset) (Q : Bilinear p m n)
    (M : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hinv : ∀ x : Domain D, Q (b x) (b x) + M (b x) + a = x.val)
    (s y u : Word p m)
    (hy : y ∈ restricted (Finset.univ.image b) id q s)
    (hu : y + u ∈ restricted (Finset.univ.image b) id q s) :
    ∀ i, cyclicDistance ((polar Q u y + (Q u u + M u)) i) < q := by
  classical
  obtain ⟨hy, hw⟩ := mem_restricted.mp hy
  obtain ⟨hu, hw'⟩ := mem_restricted.mp hu
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy
  obtain ⟨x', -, hx'⟩ := Finset.mem_image.mp hu
  have he := derivative Q M a y u
  rw [← hx', ← hx, hinv, hinv, hx] at he
  rw [← he]
  exact window_pair_confusable h s x x' (by simpa only [hx, id_eq] using hw)
    (by simpa only [hx', id_eq] using hw')

end QuadraticInverse.Bias
