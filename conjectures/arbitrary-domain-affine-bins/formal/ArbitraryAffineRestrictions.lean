import ArbitraryAffineMatched

open scoped BigOperators

namespace ArbitraryAffine

variable {p q n m : ℕ} [NeZero p]
variable {D E : Finset (Word p n)} {b : Word p m}
variable {L : Word p n →ₗ[ZMod p] Word p m} {offset : Domain D → Fin m → ℝ}

def includeDomain (hED : E ⊆ D) (x : Domain E) : Domain D := ⟨x.val, hED x.property⟩

/-- Any original separation between retained words must occur outside the
coordinates on which both bin words lie in the same prescribed window. -/
theorem separation_outside_windows (h : Preserves q b L offset)
    (hED : E ⊆ D) (J : Set (Fin m)) (s : Word p m)
    (hw : ∀ x : Domain E, ∀ j ∈ J, InWindow q (s j) (bin b L (includeDomain hED x) j))
    (x y : Domain E) (hxy : NativeDistinguishable q x.val y.val) :
    ∃ j ∉ J, Separated p q (position b L offset (includeDomain hED x) j)
      (position b L offset (includeDomain hED y) j) := by
  obtain ⟨j, hj⟩ := h.2 (includeDomain hED x) (includeDomain hED y) hxy
  refine ⟨j, ?_, hj⟩
  intro hJ
  exact window_not_separated (hw x j hJ) (hw y j hJ)
    (h.1 (includeDomain hED x) j) (h.1 (includeDomain hED y) j) hj

theorem clique_of_common_bins (hq : 1 ≤ q) (h : Preserves q b L offset)
    (hED : E ⊆ D) (hbin : ∀ x y : Domain E, bin b L (includeDomain hED x) =
      bin b L (includeDomain hED y)) :
    ∀ x y : Domain E, ¬ NativeDistinguishable q x.val y.val := by
  intro x y hxy
  obtain ⟨i, hi⟩ := h.2 (includeDomain hED x) (includeDomain hED y) hxy
  have hd := separated_requires_bin_distance hq (h.1 (includeDomain hED x) i)
    (h.1 (includeDomain hED y) i) hi
  rw [← hbin x y, sub_self] at hd
  simp [cyclicDistance] at hd
  omega

theorem clique_of_full_windows (h : Preserves q b L offset)
    (hED : E ⊆ D) (s : Word p m)
    (hw : ∀ x : Domain E, ∀ j, InWindow q (s j) (bin b L (includeDomain hED x) j)) :
    ∀ x y : Domain E, ¬ NativeDistinguishable q x.val y.val := by
  intro x y hxy
  obtain ⟨j, hj, _⟩ := separation_outside_windows h hED Set.univ s
    (fun z i _ => hw z i) x y hxy
  exact hj (Set.mem_univ j)

/-- The clique count needs only injectivity of projection on the chosen
information coordinates. -/
theorem clique_card_of_information_coordinates {k : ℕ} (hq : 1 ≤ q) (hpq : 2 * q < p)
    (E : Finset (Word p n)) (ι : Fin k → Fin n)
    (hclique : ∀ x y : Domain E, ¬ NativeDistinguishable q x.val y.val)
    (hinj : Set.InjOn (fun x : Word p n => fun j => x (ι j)) (E : Set (Word p n))) :
    E.card ≤ q ^ k := by
  classical
  let C (j : Fin k) := E.image (fun x => x (ι j))
  have hc (j : Fin k) : (C j).card ≤ q := by
    apply oneLetterClique_card hq hpq
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.lt_of_not_ge (fun hg => hclique ⟨u, hu⟩ ⟨v, hv⟩ ⟨ι j, hg⟩)
  let f (x : Domain E) (j : Fin k) : C j :=
    ⟨x.val (ι j), Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact hinj x.property y.property (funext (fun j => congrArg Subtype.val (congrFun he j)))
  have hb : E.card ≤ ∏ j : Fin k, (C j).card := by
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
  exact hb.trans (by simpa using Finset.prod_le_prod (fun j (_ : j ∈ Finset.univ) => hc j))

/-- A slice with fixed unmatched source coordinates and confined unmatched
outputs has the exact matched-coordinate density bound. -/
theorem matched_slice_card {k : ℕ} (hq : 2 ≤ q) (hpq : 2 * q < p)
    (h : Preserves q b L offset) (hED : E ⊆ D)
    (src : Fin k ↪ Fin n) (dst : Fin k ↪ Fin m)
    (e : Fin k → ZMod p ≃ ZMod p) (s : Word p m)
    (hfixed : ∀ x y : Domain E, ∀ i ∉ Set.range src, x.val i = y.val i)
    (hbin : ∀ x : Domain E, ∀ j, bin b L (includeDomain hED x) (dst j) =
      e j (x.val (src j)))
    (hw : ∀ x : Domain E, ∀ j ∉ Set.range dst,
      InWindow q (s j) (bin b L (includeDomain hED x) j)) :
    E.card ≤ (p - 1) ^ k := by
  classical
  let proj (x : Word p n) : Word p k := fun j => x (src j)
  let F := E.image proj
  have hproj : Set.InjOn proj (E : Set (Word p n)) := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ Set.range src
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun he j
    · exact hfixed ⟨x, hx⟩ ⟨y, hy⟩ i hi
  have hex (x : Domain F) : ∃ y : Domain E, proj y.val = x.val := by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp x.property
    exact ⟨⟨y, hy⟩, he⟩
  choose complete hcomplete using hex
  let subOffset (x : Domain F) (j : Fin k) := offset (includeDomain hED (complete x)) (dst j)
  have hposition (x : Domain F) (j : Fin k) :
      matchedPosition e subOffset x j = position b L offset (includeDomain hED (complete x)) (dst j) := by
    have hx := congrFun (hcomplete x) j
    unfold matchedPosition position subOffset
    rw [hbin, ← hx]
  have hmatched : MatchedPreserves e q subOffset := by
    refine ⟨fun x j => h.1 (includeDomain hED (complete x)) (dst j), ?_⟩
    intro x y hxy
    obtain ⟨i, hi⟩ := hxy
    have hd : NativeDistinguishable q (complete x).val (complete y).val :=
      ⟨src i, by simpa only [← hcomplete x, ← hcomplete y] using hi⟩
    obtain ⟨j, hj, hsep⟩ := separation_outside_windows h hED (Set.range dst)ᶜ s hw _ _ hd
    have hj' : j ∈ Set.range dst := by simpa using hj
    obtain ⟨l, rfl⟩ := hj'
    exact ⟨l, by simpa only [hposition] using hsep⟩
  rw [← Finset.card_image_iff.mpr hproj]
  exact matched_card hq hpq hmatched

/-- Fixing a finite-valued statistic retains at least one over the size of
its codomain. This applies to the correction value and to fixed coordinates. -/
theorem exists_large_value_fiber {X Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (F : Finset X) (f : X → Y) :
    ∃ y : Y, F.card ≤ Fintype.card Y *
      (F.filter (fun x => f x = y)).card := by
  classical
  let G (y : Y) := F.filter (fun x => f x = y)
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ (fun y => (G y).card)
    Finset.univ_nonempty
  refine ⟨y, ?_⟩
  calc
    F.card = ∑ z : Y, (G z).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : Y, (G y).card := Finset.sum_le_sum hy
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 2

/-- Restrict a prescribed set of original outputs to windows, retaining the
exact (q/p) fraction per constrained coordinate as a natural inequality. -/
theorem exists_windowed_subset (hq : q ≤ p) (J : Finset (Fin m)) :
    ∃ (F : Finset (Word p n)) (hFD : F ⊆ D) (s : Word p m),
      D.card * q ^ J.card ≤ F.card * p ^ J.card ∧
      ∀ x : Domain F, ∀ j ∈ J, InWindow q (s j) (bin b L (includeDomain hFD x) j) := by
  classical
  let bins (x : Word p n) (j : ↑J) := (b + L x) j.val
  obtain ⟨s, hs⟩ := exists_restriction_large hq D bins
  let F := restricted D bins q s
  have hFD : F ⊆ D := fun _ hx => (mem_restricted.mp hx).1
  let s' (j : Fin m) := if hj : j ∈ J then s ⟨j, hj⟩ else 0
  have hw (x : Domain F) (j : Fin m) (hj : j ∈ J) :
      InWindow q (s' j) (bin b L (includeDomain hFD x) j) := by
    simpa [s', hj, bins, bin, includeDomain] using (mem_restricted.mp x.property).2 ⟨j, hj⟩
  exact ⟨F, hFD, s', by simpa [F] using hs, hw⟩

theorem exists_windowed_domain (hq : q ≤ p) (h : Preserves q b L offset)
    (J : Finset (Fin m)) :
    ∃ F : Finset (Word p n), ∃ hFD : F ⊆ D,
      D.card * q ^ J.card ≤ F.card * p ^ J.card ∧
      ∀ x y : Domain F, NativeDistinguishable q x.val y.val →
        ∃ j ∉ J, Separated p q (position b L offset (includeDomain hFD x) j)
          (position b L offset (includeDomain hFD y) j) := by
  obtain ⟨F, hFD, s', hs, hw⟩ := exists_windowed_subset (D := D) (b := b) (L := L) hq J
  refine ⟨F, hFD, hs, ?_⟩
  exact separation_outside_windows h hFD (J : Set (Fin m)) s' hw

/-- Once the unmatched source coordinates are fixed, the only further loss in
the matched slice comes from the original unmatched output windows. -/
theorem matched_window_cost {k : ℕ} (hq : 2 ≤ q) (hpq : 2 * q < p)
    (h : Preserves q b L offset) (hED : E ⊆ D)
    (src : Fin k ↪ Fin n) (dst : Fin k ↪ Fin m)
    (e : Fin k → ZMod p ≃ ZMod p)
    (hfixed : ∀ x y : Domain E, ∀ i ∉ Set.range src, x.val i = y.val i)
    (hbin : ∀ x : Domain E, ∀ j, bin b L (includeDomain hED x) (dst j) =
      e j (x.val (src j))) :
    E.card * q ^ (m - k) ≤ (p - 1) ^ k * p ^ (m - k) := by
  classical
  let T := Finset.univ.image dst
  let J := Finset.univ \ T
  have hc : J.card = m - k := by
    change (Finset.univ \ T).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T)]
    simp [T, Finset.card_image_of_injective _ dst.injective]
  obtain ⟨F, hFE, s, hs, hw⟩ := exists_windowed_subset (D := E) (b := b) (L := L)
    (show q ≤ p by omega) J
  have hF (x : Domain F) (j : Fin m) (hj : j ∉ Set.range dst) : j ∈ J := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ht => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
      exact hj ⟨i, hi⟩⟩
  have hb : F.card ≤ (p - 1) ^ k :=
    matched_slice_card hq hpq h (hFE.trans hED) src dst e s
      (fun x y => hfixed (includeDomain hFE x) (includeDomain hFE y))
      (fun x => hbin (includeDomain hFE x))
      (fun x j hj => hw x j (hF x j hj))
  rw [hc] at hs
  exact hs.trans (Nat.mul_le_mul_right _ hb)

/-- An ambient completion of the selected bin forms can keep their actual
positions and fill the additional bins with zero offsets. -/
theorem preserves_completed_outputs {k : ℕ}
    (h : Preserves q b L offset) (hED : E ⊆ D)
    (old : Fin k ↪ Fin m) (new : Fin k ↪ Fin n)
    (b' : Word p n) (L' : Word p n →ₗ[ZMod p] Word p n)
    (hbin : ∀ x : Domain E, ∀ j, bin b' L' x (new j) =
      bin b L (includeDomain hED x) (old j))
    (hsel : ∀ x y : Domain E, NativeDistinguishable q x.val y.val →
      ∃ j, Separated p q (position b L offset (includeDomain hED x) (old j))
        (position b L offset (includeDomain hED y) (old j))) :
    ∃ subOffset : Domain E → Fin n → ℝ, Preserves q b' L' subOffset ∧
      ∀ x j, position b' L' subOffset x (new j) =
        position b L offset (includeDomain hED x) (old j) := by
  classical
  let subOffset (x : Domain E) (i : Fin n) :=
    if hi : i ∈ Set.range new then offset (includeDomain hED x) (old hi.choose) else 0
  have hsame (x : Domain E) (j : Fin k) :
      position b' L' subOffset x (new j) =
        position b L offset (includeDomain hED x) (old j) := by
    have hj : new j ∈ Set.range new := ⟨j, rfl⟩
    have hchoice : hj.choose = j := new.injective hj.choose_spec
    simp only [position, hbin, subOffset, dite_eq_left hj, hchoice]
  refine ⟨subOffset, ⟨?_, ?_⟩, hsame⟩
  · intro x i
    by_cases hi : i ∈ Set.range new
    · simpa only [subOffset, dite_eq_left hi] using h.1 (includeDomain hED x) (old hi.choose)
    · have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
      simpa only [subOffset, dite_eq_right hi] using
        (show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / p from ⟨le_rfl, one_div_pos.mpr hp⟩)
  · intro x y hxy
    obtain ⟨j, hj⟩ := hsel x y hxy
    exact ⟨new j, by simpa only [hsame, Separated] using hj⟩

end ArbitraryAffine
