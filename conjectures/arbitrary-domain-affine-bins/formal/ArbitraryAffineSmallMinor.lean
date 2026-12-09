import ArbitraryAffineSpec
import MaximalMinors
import Mathlib.FieldTheory.Finiteness

open Matrix

namespace ArbitraryAffine

/-- The matched-window interface, applied to subsets of the original domain.
The equality uses the same literal bin and the offsets remain those of the original chart. -/
def MatchedWindowBound {p q n : ℕ} (D : Finset (Word p n)) (b : Word p n)
    (L : Word p n →ₗ[ZMod p] Word p n) : Prop :=
  ∀ {h : ℕ} (E : Finset (Word p n)) (hED : E ⊆ D)
    (src dst : Fin h ↪ Fin n) (e : Fin h → ZMod p ≃ ZMod p),
    (∀ x y : Domain E, ∀ i ∉ Set.range src, x.val i = y.val i) →
    (∀ x : Domain E, ∀ j,
      bin b L (⟨x.val, hED x.property⟩ : Domain D) (dst j) = e j (x.val (src j))) →
    E.card * q ^ (n - h) ≤ (p - 1) ^ h * p ^ (n - h)

private theorem large_fiber {X Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (D : Finset X) (f : X → Y) :
    ∃ z : Y, D.card ≤ Fintype.card Y * (D.filter (fun x => f x = z)).card := by
  classical
  let E (z : Y) := D.filter (fun x => f x = z)
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (fun z => (E z).card)
    Finset.univ_nonempty
  refine ⟨z, ?_⟩
  calc
    D.card = ∑ z : Y, (E z).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : Y, (E z).card := Finset.sum_le_sum hz
    _ = _ := by simp [E]

theorem inverseMatrix_unit {p n : ℕ} [Fact (Nat.Prime p)]
    (L : Word p n ≃ₗ[ZMod p] Word p n) :
    IsUnit L.symm.toLinearMap.toMatrix'.det := by
  apply (L.symm.toLinearMap.toMatrix'.isUnit_iff_isUnit_det).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  exact L.symm.injective (by simpa only [LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_coe] using h)

private def inverseAffine {F : Type*} [Field F] (c : F) (hc : c ≠ 0) (a b : F) : F ≃ F where
  toFun x := c⁻¹ * (x - a) + b
  invFun y := c * (y - b) + a
  left_inv x := by simp [hc]
  right_inv y := by simp [hc]

/-- The exact cost of the two fibers followed by the unmatched-output window cost.
The decomposition may be the same one used in the large-minor branch. -/
theorem smallMinor_count {p q n h : ℕ} [Fact (Nat.Prime p)]
    (D : Finset (Word p n)) (b : Word p n)
    (L : Word p n ≃ₗ[ZMod p] Word p n)
    (S Q : Matrix (Fin n) (Fin n) (ZMod p))
    (hT : L.symm.toLinearMap.toMatrix' = S + Q)
    (hs : ∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v)
    (src dst : Fin h ↪ Fin n) (hm : ∀ j, S (src j) (dst j) ≠ 0)
    (hcost : MatchedWindowBound (q := q) D b L.toLinearMap) :
    D.card * q ^ (n-h) ≤ p ^ (Q.rank + 2*(n-h)) * (p-1)^h := by
  classical
  let R := LinearMap.range Q.mulVecLin
  let correction (x : Word p n) : R :=
    ⟨Q *ᵥ (L x), ⟨L x, rfl⟩⟩
  have hR : Fintype.card R = p ^ Q.rank := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    rfl
  obtain ⟨a, ha⟩ := large_fiber D correction
  let A := D.filter (fun x => correction x = a)
  have hA : D.card ≤ p^Q.rank * A.card := by simpa only [hR] using ha
  let U := {i : Fin n // i ∉ Set.range src}
  let unmatched (x : Word p n) : U → ZMod p := fun i => x i
  have hU : Fintype.card U = n-h := by
    change Fintype.card {i : Fin n // i ∉ Set.range src} = _
    rw [Fintype.card_subtype_compl]
    change Fintype.card (Fin n) - Fintype.card (Set.range (src : Fin h → Fin n)) = _
    rw [Set.card_range_of_injective src.injective]
    simp
  obtain ⟨v, hv⟩ := large_fiber A unmatched
  let E := A.filter (fun x => unmatched x = v)
  have hE : A.card ≤ p^(n-h) * E.card := by
    simpa only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, hU] using hv
  have hED : E ⊆ D := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let e (j : Fin h) := inverseAffine (S (src j) (dst j)) (hm j) (a.val (src j)) (b (dst j))
  have hfixed (x y : Domain E) (i : Fin n) (hi : i ∉ Set.range src) :
      x.val i = y.val i := by
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    exact congrFun (hx.trans hy.symm) (⟨i,hi⟩ : U)
  have hbin (x : Domain E) (j : Fin h) :
      bin b L.toLinearMap (⟨x.val,hED x.property⟩ : Domain D) (dst j) =
      e j (x.val (src j)) := by
    have hxA : x.val ∈ A := (Finset.mem_filter.mp x.property).1
    have hxQ : Q *ᵥ (L x.val) = a.val :=
      congrArg Subtype.val (Finset.mem_filter.mp hxA).2
    have hxInv : (S+Q) *ᵥ (L x.val) = x.val := by
      rw [← hT, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, L.symm_apply_apply]
    rw [add_mulVec, hxQ] at hxInv
    have heq := congrFun hxInv (src j)
    rw [Pi.add_apply, ArbitraryAffineMatrix.matched_apply S hs _ _ (hm j)] at heq
    change b (dst j) + L x.val (dst j) =
      (S (src j) (dst j))⁻¹ * (x.val (src j) - a.val (src j)) + b (dst j)
    rw [← heq, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ (hm j), one_mul, add_comm]
  have hW := hcost E hED src dst e hfixed hbin
  calc
    D.card * q^(n-h) ≤ (p^Q.rank * (p^(n-h) * E.card)) * q^(n-h) :=
      Nat.mul_le_mul_right _ (hA.trans (Nat.mul_le_mul_left _ hE))
    _ = (p^Q.rank * p^(n-h)) * (E.card * q^(n-h)) := by ring
    _ ≤ (p^Q.rank * p^(n-h)) * ((p-1)^h * p^(n-h)) :=
      Nat.mul_le_mul_left _ hW
    _ = p^(Q.rank + 2*(n-h)) * (p-1)^h := by
      rw [pow_add, pow_mul]
      ring

/-- The convenient weakened count used in the paper's small-minor threshold. -/
theorem smallMinor_bound {p q n h k : ℕ} [Fact (Nat.Prime p)]
    (hq : 2 ≤ q) (D : Finset (Word p n)) (b : Word p n)
    (L : Word p n ≃ₗ[ZMod p] Word p n)
    (S Q : Matrix (Fin n) (Fin n) (ZMod p))
    (hT : L.symm.toLinearMap.toMatrix' = S + Q)
    (hs : ∀ i u v, S i u ≠ 0 → S i v ≠ 0 → u = v)
    (src dst : Fin h ↪ Fin n) (hm : ∀ j, S (src j) (dst j) ≠ 0)
    (hr : Q.rank ≤ 3*k) (hl : n ≤ h + Q.rank)
    (hcost : MatchedWindowBound (q := q) D b L.toLinearMap) :
    D.card ≤ (p-1)^n * p^(9*k) := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hp' : 0 < p-1 := by have := Nat.Prime.two_le (Fact.out : Nat.Prime p); omega
  have hh : h ≤ n := by simpa using Fintype.card_le_of_injective src src.injective
  have hq' : 1 ≤ q^(n-h) := Nat.one_le_pow _ _ (by omega)
  have hb := smallMinor_count D b L S Q hT hs src dst hm hcost
  calc
    D.card ≤ D.card * q^(n-h) := by simpa using Nat.mul_le_mul_left D.card hq'
    _ ≤ p^(Q.rank + 2*(n-h)) * (p-1)^h := hb
    _ ≤ p^(9*k) * (p-1)^n := Nat.mul_le_mul
      (Nat.pow_le_pow_right hp (by omega)) (Nat.pow_le_pow_right hp' hh)
    _ = _ := Nat.mul_comm _ _

end ArbitraryAffine
