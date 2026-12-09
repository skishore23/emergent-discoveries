import ArbitraryAffineRestrictions
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators

namespace ArbitraryAffine

variable {p n m : ℕ} [Fact (Nat.Prime p)]

theorem information_coordinates (V : Submodule (ZMod p) (Word p n)) :
    ∃ ι : Fin (Module.finrank (ZMod p) V) ↪ Fin n,
      Function.Injective (fun x : V => fun j => x.val (ι j)) := by
  classical
  let c (i : Fin n) : Module.Dual (ZMod p) V := (LinearMap.proj i).comp V.subtype
  have hc : Submodule.span (ZMod p) (Set.range c) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have he : ∃ i : Fin n, x.val i ≠ 0 := by
      by_contra! hh
      exact hx (Subtype.ext (funext hh))
    obtain ⟨i, hi⟩ := he
    exact ⟨c i, ⟨i, rfl⟩, hi⟩
  have hd : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range c)) =
      Module.finrank (ZMod p) V := by
    rw [hc, finrank_top, Subspace.dual_finrank_eq]
  obtain ⟨basis, hbasis, hs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq
    (ZMod p) (Set.range c)
  let v := basis ∘ (finCongr hd).symm
  have hv (j) : v j ∈ Set.range c := hbasis _
  choose pick hpick using hv
  have hpi : Function.Injective pick := by
    intro x y he
    apply (finCongr hd).symm.injective
    apply hli.injective
    change v x = v y
    rw [← hpick x, ← hpick y, he]
  refine ⟨⟨pick, hpi⟩, ?_⟩
  intro x y he
  have hvan : Submodule.span (ZMod p) (Set.range v) ≤
      LinearMap.ker (Module.Dual.eval (ZMod p) V (x - y)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← hpick j]
    apply LinearMap.mem_ker.mpr
    change x.val (pick j) - y.val (pick j) = 0
    exact sub_eq_zero.mpr (congrFun he j)
  have hsp : Submodule.span (ZMod p) (Set.range v) = ⊤ := by
    rw [show Set.range v = Set.range basis from
      (finCongr hd).symm.surjective.range_comp basis, hs, hc]
  rw [hsp] at hvan
  apply Subtype.ext
  funext i
  have he' := LinearMap.mem_ker.mp (hvan (show c i ∈ (⊤ : Submodule _ _) from trivial))
  exact sub_eq_zero.mp he'

theorem word_finrank : Module.finrank (ZMod p) (Word p n) = n := by
  rw [Module.finrank_pi_fintype]
  simp

theorem rank_add_kernel (L : Word p n →ₗ[ZMod p] Word p m) :
    Module.finrank (ZMod p) (LinearMap.range L) + Module.finrank (ZMod p) (LinearMap.ker L) = n :=
  L.finrank_range_add_finrank_ker.trans word_finrank

theorem rank_le_width (L : Word p n →ₗ[ZMod p] Word p m) :
    Module.finrank (ZMod p) (LinearMap.range L) ≤ m :=
  (Submodule.finrank_le _).trans_eq word_finrank

theorem card_word_submodule (V : Submodule (ZMod p) (Word p n)) [Fintype V] :
    Fintype.card V = p ^ Module.finrank (ZMod p) V := by
  classical
  have hh := Fintype.card_congr (Module.finBasis (ZMod p) V).equivFun.toEquiv
  simpa [ZMod.card] using hh

theorem rank_fiber_clique_bound {q : ℕ} (hq : 2 ≤ q) (hpq : 2*q < p)
    (D : Finset (Word p n)) (b : Word p m) (L : Word p n →ₗ[ZMod p] Word p m)
    (offset : Domain D → Fin m → ℝ) (h : Preserves q b L offset) :
    D.card ≤ p ^ Module.finrank (ZMod p) (LinearMap.range L) *
      q ^ Module.finrank (ZMod p) (LinearMap.ker L) := by
  classical
  obtain ⟨ι, hι⟩ := information_coordinates (LinearMap.ker L)
  let W := LinearMap.range L
  let _ : Fintype W := Fintype.ofFinite W
  let f : Word p n → W := L.rangeRestrict
  have hF (y : W) : (D.filter (fun x => f x = y)).card ≤
      q ^ Module.finrank (ZMod p) (LinearMap.ker L) := by
    let F := D.filter (fun x => f x = y)
    have hFD : F ⊆ D := Finset.filter_subset _ _
    have hf (x : Domain F) : L x.val = y.val :=
      congrArg Subtype.val (Finset.mem_filter.mp x.property).2
    have hc := clique_of_common_bins (show 1 ≤ q by omega) h hFD
      (fun x z => by change b + L x.val = b + L z.val; rw [hf x, hf z])
    apply clique_card_of_information_coordinates (by omega) hpq F ι hc
    intro x hx z hz he
    have hk : x - z ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub, hf ⟨x, hx⟩, hf ⟨z, hz⟩, sub_self]
    let w : LinearMap.ker L := ⟨x - z, hk⟩
    have hw : w = 0 := hι (funext fun j => by
      change x (ι j) - z (ι j) = 0
      exact sub_eq_zero.mpr (congrFun he j))
    exact sub_eq_zero.mp (congrArg Subtype.val hw)
  calc
    D.card = ∑ y : W, (D.filter (fun x => f x = y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : W, q ^ Module.finrank (ZMod p) (LinearMap.ker L) :=
      Finset.sum_le_sum (fun y _ => hF y)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_word_submodule]
                rfl

/-- Select information coordinates of the range, and add information
coordinates of the kernel to complete those original forms. -/
theorem select_and_complete (L : Word p n →ₗ[ZMod p] Word p m) :
    let r := Module.finrank (ZMod p) (LinearMap.range L)
    ∃ (old : Fin r ↪ Fin m) (new : Fin r ↪ Fin n)
      (L' : Word p n ≃ₗ[ZMod p] Word p n), ∀ x i, L' x (new i) = L x (old i) := by
  classical
  dsimp only
  let r := Module.finrank (ZMod p) (LinearMap.range L)
  let d := Module.finrank (ZMod p) (LinearMap.ker L)
  obtain ⟨old, hold⟩ := information_coordinates (LinearMap.range L)
  obtain ⟨kern, hkern⟩ := information_coordinates (LinearMap.ker L)
  let idx : Fin r ⊕ Fin d ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (rank_add_kernel L))
  let new : Fin r ↪ Fin n := ⟨fun i => idx (Sum.inl i), idx.injective.comp Sum.inl_injective⟩
  let forms : Fin r ⊕ Fin d → Word p n →ₗ[ZMod p] ZMod p :=
    Sum.elim (fun i => (LinearMap.proj (old i)).comp L) (fun j => LinearMap.proj (kern j))
  let P : Word p n →ₗ[ZMod p] Word p n := LinearMap.pi (fun i => forms (idx.symm i))
  have hl (x : Word p n) (i : Fin r) : P x (new i) = L x (old i) := by
    simp [P, new, forms]
  have hk (x : Word p n) (i : Fin d) : P x (idx (Sum.inr i)) = x (kern i) := by
    simp [P, forms]
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have he := LinearMap.mem_ker.mp hx
    have hL : L x = 0 := by
      have he' : L.rangeRestrict x = 0 := hold (funext fun i => by
        change L x (old i) = 0
        rw [← hl, he]
        rfl)
      exact congrArg Subtype.val he'
    have hK : (⟨x, hL⟩ : LinearMap.ker L) = 0 := hkern (funext fun i => by
      change x (kern i) = 0
      rw [← hk x i, he]
      rfl)
    exact congrArg Subtype.val hK
  exact ⟨old, new, LinearEquiv.ofBijective P ⟨inj, Finite.surjective_of_injective inj⟩, hl⟩

end ArbitraryAffine
