import NativeCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace QuadraticInverse

open ArbitraryAffine (Domain NativeDistinguishable Word)
open scoped BigOperators

private theorem same_bin_not_separated {p n m q : ℕ} [Fact (Nat.Prime p)]
    {D : Finset (Word p n)} {b : Domain D → Word p m}
    {offset : Domain D → Fin m → ℝ} (hq : 1 ≤ q) (hp : Preserves q b offset)
    {x y : Domain D} {j : Fin m} (he : b x j = b y j) :
    ¬ (q : ℝ) / p < |position b offset x j - position b offset y j| := by
  have hpx : 0 ≤ offset x j ∧ offset x j < 1 / (p : ℝ) := hp.1 x j
  have hpy : 0 ≤ offset y j ∧ offset y j < 1 / (p : ℝ) := hp.1 y j
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (p : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hle : (1 : ℝ) / p ≤ (q : ℝ) / p := div_le_div_of_nonneg_right hq' hpos.le
  have ha : |offset x j - offset y j| < 1 / (p : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith
  have hdiff : position b offset x j - position b offset y j =
      offset x j - offset y j := by
    unfold position
    rw [he]
    ring
  rw [hdiff]
  linarith

private theorem card_le_largest_fiber {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (f : X → Y) :
    ∃ c : Y, Fintype.card X ≤ Fintype.card Y * Fintype.card {x : X // f x = c} := by
  classical
  let T (c : Y) := (Finset.univ : Finset X).filter (fun x => f x = c)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset Y)
    (fun y => (T y).card) Finset.univ_nonempty
  have hcard : (T c).card = Fintype.card {x : X // f x = c} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun x => by simp [T])
  refine ⟨c, ?_⟩
  calc
    Fintype.card X = ∑ y : Y, (T y).card := by
      simpa only [T, Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise (f := f)
          (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _y : Y, (T c).card := Finset.sum_le_sum hc
    _ = Fintype.card Y * Fintype.card {x : X // f x = c} := by
      simp [hcard]

/-- Transport a largest fixed-bin class to a native square affine chart,
using selected original kernel and range coordinates. -/
theorem exists_native_square_chart {p q n m : ℕ} [Fact (Nat.Prime p)]
    {D : Finset (Word p n)} (b : Domain D → Word p m)
    (offset : Domain D → Fin m → ℝ) (hq : 1 ≤ q) (hp : Preserves q b offset)
    (A : Word p m →ₗ[ZMod p] Word p n) (a : Word p n)
    (hA : ∀ x : Domain D, A (b x) + a = x.val)
    (S : Finset (Fin m)) (R : Finset (Fin n))
    (hS : S.card = Module.finrank (ZMod p) A.ker)
    (hR : R.card = Module.finrank (ZMod p) A.range)
    (hk : Function.Injective (fun z : A.ker => restrictAxes S z.val))
    (hr : Function.Injective (fun z : A.range => restrictAxes R z.val)) :
    let k := Module.finrank (ZMod p) A.range
    ∃ D₂ : Finset (Word p k), ∃ b₂ : Word p k,
      ∃ L₂ : Word p k ≃ₗ[ZMod p] Word p k,
      ∃ offset₂ : Domain D₂ → Fin k → ℝ,
        D.card ≤ p ^ (m - k) * D₂.card ∧
        ArbitraryAffine.Preserves q b₂ L₂.toLinearMap offset₂ := by
  classical
  let k := Module.finrank (ZMod p) A.range
  change ∃ D₂ : Finset (Word p k), ∃ b₂ : Word p k,
      ∃ L₂ : Word p k ≃ₗ[ZMod p] Word p k,
      ∃ offset₂ : Domain D₂ → Fin k → ℝ, _ ∧ _
  have hsum := A.finrank_range_add_finrank_ker
  change k + Module.finrank (ZMod p) A.ker =
      Module.finrank (ZMod p) (Fin m → ZMod p) at hsum
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hS] at hsum
  have hfree : Fintype.card (↥Sᶜ) = k := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega
  let eR : Fin k ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR])).symm
  let eS : Fin k ≃ ↥Sᶜ := (Fintype.equivFinOfCardEq hfree).symm
  let srcAxes := LinearEquiv.piCongrLeft (ZMod p) (fun _ : R => ZMod p) eR
  let binAxes := LinearEquiv.piCongrLeft (ZMod p) (fun _ : ↥Sᶜ => ZMod p) eS
  let M := (binAxes.trans (LinearEquiv.ofBijective (nativeMinor A S R)
    (nativeMinor_bijective A S R hS hR hk hr))).trans srcAxes.symm
  obtain ⟨c,hc⟩ := card_le_largest_fiber (fun x : Domain D => restrictAxes S (b x))
  let T := {x : Domain D // restrictAxes S (b x) = c}
  let proj (x : T) : Word p k := srcAxes.symm (restrictAxes R x.val.val)
  have hproj : Function.Injective proj := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have hs : restrictAxes R x.val.val = restrictAxes R y.val.val := srcAxes.symm.injective hxy
    rw [← hA x.val, ← hA y.val, map_add, map_add, add_right_cancel_iff] at hs
    have hsame : (⟨A (b x.val), LinearMap.mem_range_self A _⟩ : A.range) =
        ⟨A (b y.val), LinearMap.mem_range_self A _⟩ := hr hs
    rw [← hA x.val, ← hA y.val]
    exact congrArg (fun v : A.range => v.val + a) hsame
  let D₂ := Finset.univ.image proj
  let forward (x : T) : Domain D₂ := ⟨proj x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hforward : Function.Bijective forward := by
    constructor
    · intro x y h
      exact hproj (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
      exact ⟨x, Subtype.ext hx⟩
  let eqv := Equiv.ofBijective forward hforward
  let back (x : Domain D₂) : Domain D := (eqv.symm x).val
  let shift : Word p k := srcAxes.symm (restrictAxes R (A (extendAxes S c) + a))
  let b₂ := - M.symm shift
  let offset₂ (x : Domain D₂) (i : Fin k) := offset (back x) (eS i)
  have hback (x : Domain D₂) : proj (eqv.symm x) = x.val := by
    exact congrArg Subtype.val (eqv.apply_symm_apply x)
  have hbin (x : Domain D₂) :
      b₂ + M.symm x.val = binAxes.symm (restrictAxes Sᶜ (b (back x))) := by
    have hx := nativeMinor_fiber A S R a (b (back x))
    have he : restrictAxes S (b (back x)) = c := (eqv.symm x).property
    rw [he, hA] at hx
    have hx' := congrArg srcAxes.symm hx
    change proj (eqv.symm x) = _ at hx'
    rw [hback] at hx'
    have hh : x.val = M (binAxes.symm (restrictAxes Sᶜ (b (back x)))) + shift := by
      simpa [M, shift] using hx'
    rw [hh, map_add, M.symm_apply_apply]
    change -M.symm shift + (_ + M.symm shift) = _
    abel
  have hproj_apply (x : Domain D₂) (i : Fin k) : x.val i = (back x).val (eR i) := by
    rw [← hback x]
    rfl
  have hposition (x : Domain D₂) (i : Fin k) :
      ArbitraryAffine.position b₂ M.symm.toLinearMap offset₂ x i =
        position b offset (back x) (eS i) := by
    unfold ArbitraryAffine.position ArbitraryAffine.bin position
    change (((b₂ + M.symm x.val) i).val : ℝ) / p + offset₂ x i = _
    rw [hbin]
    rfl
  refine ⟨D₂, b₂, M.symm, offset₂, ?_, ?_⟩
  · have hc' : D.card ≤ Fintype.card (S → ZMod p) * Fintype.card T := by
      simpa only [Fintype.card_coe] using hc
    rw [Fintype.card_congr eqv, Fintype.card_coe] at hc'
    simpa [ZMod.card, Fintype.card_coe, show S.card = m - k by omega] using hc'
  · constructor
    · intro x i
      exact hp.1 (back x) (eS i)
    · intro x y hd
      have hdist : NativeDistinguishable q (back x).val (back y).val := by
        obtain ⟨i, hi⟩ := hd
        exact ⟨eR i, by simpa only [hproj_apply] using hi⟩
      obtain ⟨j, hj₁, hj₂⟩ := hp.2 (back x) (back y) hdist
      have hj : j ∉ S := by
        intro hjS
        have hc₁ : b (back x) j = c ⟨j,hjS⟩ :=
          congrFun (eqv.symm x).property ⟨j,hjS⟩
        have hc₂ : b (back y) j = c ⟨j,hjS⟩ :=
          congrFun (eqv.symm y).property ⟨j,hjS⟩
        exact same_bin_not_separated hq hp (hc₁.trans hc₂.symm) hj₁
      let i := eS.symm ⟨j, Finset.mem_compl.mpr hj⟩
      have hi : (eS i : Fin m) = j := congrArg Subtype.val (eS.apply_symm_apply _)
      refine ⟨i, ?_, ?_⟩
      · rw [hposition, hposition, hi]
        exact hj₁
      · rw [hposition, hposition, hi]
        exact hj₂

end QuadraticInverse
