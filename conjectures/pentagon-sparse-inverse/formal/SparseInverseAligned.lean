import SparseInverseScalar
import ArbitraryAffineRestrictions

namespace SparseInverse

def includeDomain {n : ℕ} {D E : Finset (Word n)} (hED : E ⊆ D) (x : Domain E) : Domain D :=
  ⟨x.val, hED x.property⟩

abbrev StrictSeparated := ArbitraryAffine.Separated 5 2

abbrev InWindow := ArbitraryAffine.InWindow (p := 5) 2

theorem preserves_separation {n m : ℕ} {D : Finset (Word n)}
    {b : Domain D → Word m} {offset : Domain D → Fin m → ℝ}
    (h : Preserves b offset) (x y : Domain D) (hxy : NativeDistinguishable x.val y.val) :
    ∃ j, StrictSeparated (position b offset x j) (position b offset y j) :=
  h.2 x y hxy

theorem equal_bin_not_separated {n m : ℕ} {D : Finset (Word n)}
    {b : Domain D → Word m} {offset : Domain D → Fin m → ℝ}
    (h : Preserves b offset) {x y : Domain D} {j : Fin m} (hb : b x j = b y j) :
    ¬ StrictSeparated (position b offset x j) (position b offset y j) := by
  intro hs
  have he := ArbitraryAffine.separated_requires_bin_distance (p := 5) (q := 2)
    (by decide) (h.1 x j) (h.1 y j) hs
  rw [hb, sub_self] at he
  simp [ArbitraryAffine.cyclicDistance] at he

theorem shared_window_not_separated {n m : ℕ} {D : Finset (Word n)}
    {b : Domain D → Word m} {offset : Domain D → Fin m → ℝ}
    (h : Preserves b offset) {x y : Domain D} {j : Fin m} {s : ZMod 5}
    (hx : InWindow s (b x j)) (hy : InWindow s (b y j)) :
    ¬ StrictSeparated (position b offset x j) (position b offset y j) :=
  ArbitraryAffine.window_not_separated hx hy (h.1 x j) (h.1 y j)

/-- The source and bin embeddings specify the same list of matched coordinates. -/
structure AlignedMatch {n m : ℕ} {D : Finset (Word n)} (b : Domain D → Word m) (k : ℕ) where
  source : Fin k ↪ Fin n
  output : Fin k ↪ Fin m
  forward : Fin k → (ZMod 5 ≃ ZMod 5)
  equation : ∀ x j, b x (output j) = forward j (x.val (source j))

/-- The signed equations have the inverse orientation, from bins to source. -/
structure SignedMatch {n m : ℕ} {D : Finset (Word n)} (b : Domain D → Word m) (k : ℕ) where
  source : Fin k ↪ Fin n
  output : Fin k ↪ Fin m
  constant : Fin k → ZMod 5
  sign : Fin k → ℤ
  sign_unit : ∀ j, sign j = 1 ∨ sign j = -1
  equation : ∀ x j, x.val (source j) = constant j + (sign j : ZMod 5) * b x (output j)

private def signedEquiv (c : ZMod 5) (e : ℤ) (he : e = 1 ∨ e = -1) : ZMod 5 ≃ ZMod 5 where
  toFun := fun x => c + (e : ZMod 5) * x
  invFun := fun x => (e : ZMod 5) * (x-c)
  left_inv x := by rcases he with rfl | rfl <;> simp
  right_inv x := by rcases he with rfl | rfl <;> simp

def SignedMatch.toAligned {n m k : ℕ} {D : Finset (Word n)} {b : Domain D → Word m}
    (M : SignedMatch b k) : AlignedMatch b k where
  source := M.source
  output := M.output
  forward := fun j => (signedEquiv (M.constant j) (M.sign j) (M.sign_unit j)).symm
  equation x j := by
    apply (signedEquiv (M.constant j) (M.sign j) (M.sign_unit j)).injective
    rw [Equiv.apply_symm_apply]
    exact (M.equation x j).symm

theorem aligned_slice_card {n m k : ℕ} {D E : Finset (Word n)} {b : Domain D → Word m}
    {offset : Domain D → Fin m → ℝ} (h : Preserves b offset) (M : AlignedMatch b k)
    (hED : E ⊆ D) (s : Word m)
    (hfixed : ∀ x y : Domain E, ∀ i ∉ Set.range M.source, x.val i = y.val i)
    (hw : ∀ x : Domain E, ∀ j ∉ Set.range M.output, InWindow (s j) (b (includeDomain hED x) j)) :
    E.card ≤ 4 ^ k := by
  classical
  let proj (x : Word n) : Word k := fun j => x (M.source j)
  let F := E.image proj
  have hproj : Set.InjOn proj (E : Set (Word n)) := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ Set.range M.source
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun he j
    · exact hfixed ⟨x, hx⟩ ⟨y, hy⟩ i hi
  have hex (x : Domain F) : ∃ y : Domain E, proj y.val = x.val := by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp x.property
    exact ⟨⟨y, hy⟩, he⟩
  choose complete hcomplete using hex
  let subOffset (x : Domain F) (j : Fin k) := offset (includeDomain hED (complete x)) (M.output j)
  have hposition (x : Domain F) (j : Fin k) :
      ArbitraryAffine.matchedPosition M.forward subOffset x j =
        position b offset (includeDomain hED (complete x)) (M.output j) := by
    have hx := congrFun (hcomplete x) j
    unfold ArbitraryAffine.matchedPosition position subOffset
    rw [M.equation, ← hx]
    rfl
  have hmatched : ArbitraryAffine.MatchedPreserves M.forward 2 subOffset := by
    refine ⟨fun x j => h.1 (includeDomain hED (complete x)) (M.output j), ?_⟩
    intro x y hxy
    obtain ⟨i, hi⟩ := hxy
    have hd : NativeDistinguishable (complete x).val (complete y).val :=
      ⟨M.source i, by
        change 2 ≤ cyclicDistance (y.val i - x.val i) at hi
        simpa only [← hcomplete x, ← hcomplete y] using hi⟩
    obtain ⟨j, hj⟩ := preserves_separation h (includeDomain hED (complete x)) (includeDomain hED (complete y)) hd
    have hj' : j ∈ Set.range M.output := by
      by_contra hn
      exact shared_window_not_separated h (hw _ j hn) (hw _ j hn) hj
    obtain ⟨l, rfl⟩ := hj'
    exact ⟨l, by simpa only [hposition] using hj⟩
  rw [← Finset.card_image_iff.mpr hproj]
  exact ArbitraryAffine.matched_card (by decide) (by decide) hmatched

theorem aligned_window_cost {n m k : ℕ} {D E : Finset (Word n)} {b : Domain D → Word m}
    {offset : Domain D → Fin m → ℝ} (h : Preserves b offset) (M : AlignedMatch b k)
    (hED : E ⊆ D)
    (hfixed : ∀ x y : Domain E, ∀ i ∉ Set.range M.source, x.val i = y.val i) :
    E.card * 2 ^ (m-k) ≤ 4 ^ k * 5 ^ (m-k) := by
  classical
  let J := Finset.univ \ Finset.univ.image M.output
  have hc : J.card = m-k := by
    change (Finset.univ \ Finset.univ.image M.output).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ M.output.injective]
    simp
  let bins (x : Domain E) (j : ↑J) := b (includeDomain hED x) j.val
  obtain ⟨s, hs⟩ := ArbitraryAffine.exists_restriction_large (p := 5) (q := 2)
    (by decide) (Finset.univ : Finset (Domain E)) bins
  let A := ArbitraryAffine.restricted Finset.univ bins 2 s
  let F := A.image Subtype.val
  have hcard : F.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hFE : F ⊆ E := fun x hx => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  let s' (j : Fin m) := if hj : j ∈ J then s ⟨j, hj⟩ else 0
  have hw (x : Domain F) (j) (hj : j ∉ Set.range M.output) :
      InWindow (s' j) (b (includeDomain (hFE.trans hED) x) j) := by
    have hj' : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact hj ⟨i, hi⟩⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.property
    have he : y = includeDomain hFE x := Subtype.ext hyx
    have hh := (ArbitraryAffine.mem_restricted.mp hy).2 (⟨j, hj'⟩ : ↑J)
    simpa [s', hj', bins, he, includeDomain] using hh
  have hf := aligned_slice_card h M (hFE.trans hED) s'
    (fun x y => hfixed (includeDomain hFE x) (includeDomain hFE y)) hw
  have hh : E.card * 2^(m-k) ≤ F.card * 5^(m-k) := by
    rw [hcard]
    simpa only [Finset.card_univ, Fintype.card_coe, hc] using hs
  exact hh.trans (Nat.mul_le_mul_right _ hf)

/-- Matched dilation after fixing the unmatched source coordinates. -/
theorem aligned_dilation {n m k : ℕ} {D : Finset (Word n)} {b : Domain D → Word m}
    {offset : Domain D → Fin m → ℝ} (h : Preserves b offset) (M : AlignedMatch b k) :
    D.card * 2^(m-k) ≤ 5^(n-k) * (4^k * 5^(m-k)) := by
  classical
  let J := Finset.univ \ Finset.univ.image M.source
  have hc : J.card = n-k := by
    change (Finset.univ \ Finset.univ.image M.source).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ M.source.injective]
    simp
  let f (x : Word n) (j : ↑J) := x j.val
  obtain ⟨v, hv⟩ := ArbitraryAffine.exists_large_value_fiber D f
  let E := D.filter (fun x => f x = v)
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hf (x y : Domain E) (j) (hj : j ∉ Set.range M.source) : x.val j = y.val j := by
    have hj' : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact hj ⟨i, hi⟩⟩
    exact congrFun ((Finset.mem_filter.mp x.property).2.trans
      (Finset.mem_filter.mp y.property).2.symm) (⟨j, hj'⟩ : ↑J)
  have hv' : D.card ≤ 5^(n-k) * E.card := by simpa [E, ZMod.card, hc] using hv
  have hw := aligned_window_cost h M hED hf
  calc
    _ ≤ (5^(n-k) * E.card) * 2^(m-k) := Nat.mul_le_mul_right _ hv'
    _ = 5^(n-k) * (E.card * 2^(m-k)) := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hw

end SparseInverse
