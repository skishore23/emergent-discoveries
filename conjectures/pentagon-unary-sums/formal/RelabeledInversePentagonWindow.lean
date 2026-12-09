import RelabeledInversePentagonSpec
import ArbitraryAffineMinorBound
import MaximalMinors

open scoped BigOperators
open Matrix

namespace RelabeledInverse

open ArbitraryAffine (Domain Word)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 1200000

private theorem binary_of_window {s a : ZMod 5}
    (h : ArbitraryAffine.InWindow 2 s a) : a - s = 0 ∨ a - s = 1 := by
  have hv : (a-s).val = 0 ∨ (a-s).val = 1 := by
    change (a-s).val < 2 at h
    omega
  rcases hv with hv | hv
  · left
    exact ZMod.val_injective 5 (by simpa using hv)
  · right
    exact ZMod.val_injective 5 (hv.trans (by decide : (1 : ZMod 5).val = 1).symm)

/-- On this physical window the unary decoder has the chord matrix as
its linear part in the centered binary bin word. -/
theorem unaryDecoder_on_window {n m : ℕ} (a : Word 5 n) (g : UnaryTerms 5 n m)
    (s y : Word 5 m) (h : ∀ j, ArbitraryAffine.InWindow 2 (s j) (y j)) :
    unaryDecoder a g y = unaryDecoder a g s + (chordMatrix g s).mulVecLin (y-s) := by
  funext i
  change a i + (∑ j, g j (y j)) i =
    a i + (∑ j, g j (s j)) i + ((chordMatrix g s) *ᵥ (y-s)) i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, chordMatrix, Pi.sub_apply]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rcases binary_of_window (h j) with h₀ | h₁
  · simp [sub_eq_zero.mp h₀]
  · have he : y j = s j + 1 := by
      rw [sub_eq_iff_eq_add] at h₁
      simpa only [add_comm] using h₁
    rw [h₁, mul_one, he]
    abel

private theorem minor_onColumns {n m k : ℕ} (T : Matrix (Fin n) (Fin m) (ZMod 5))
    (rows : Fin k ↪ Fin n) (cols : Fin k ↪ Fin m) (u : Word 5 k) (i : Fin k) :
    T.mulVecLin (ArbitraryAffine.onColumns cols u) (rows i) =
      ((T.submatrix rows cols) *ᵥ u) i := by
  classical
  change (T *ᵥ ArbitraryAffine.onColumns cols u) (rows i) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  let f (j : Fin m) := T (rows i) j * ArbitraryAffine.onColumns cols u j
  change (∑ j, f j) = _
  calc
    _ = ∑ j ∈ Finset.univ.image cols, f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hh : j ∉ Set.range cols := fun ⟨l, hl⟩ =>
        hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)
      simp [f, ArbitraryAffine.onColumns_zero_of_outside _ _ hh]
    _ = _ := by
      rw [Finset.sum_image cols.injective.injOn]
      simp [f]

private theorem window_energy {n m k : ℕ}
    (F : Finset (Word 5 m)) (s : Word 5 m)
    (decoder : Word 5 m → Word 5 n) (a : Word 5 n)
    (T : Matrix (Fin n) (Fin m) (ZMod 5))
    (rows : Fin k ↪ Fin n) (left right : Fin k ↪ Fin m)
    (hdis : Disjoint (Set.range left) (Set.range right))
    (hl : IsUnit (T.submatrix rows left).det) (hr : IsUnit (T.submatrix rows right).det)
    (hwindow : ∀ y ∈ F, ∀ j, ArbitraryAffine.InWindow 2 (s j) (y j))
    (hdec : ∀ y ∈ F, decoder y = a + T.mulVecLin (y-s))
    (hcap : ∀ i, (F.image (fun y => decoder y i)).card ≤ 2) :
    F.card * 8^k ≤ 2^m * 7^k := by
  classical
  let L := ArbitraryAffineMatrix.minorEquiv T rows left hl
  let R := ArbitraryAffineMatrix.minorEquiv T rows right hr
  let J := Finset.univ \ ((Finset.univ.image left) ∪ (Finset.univ.image right))
  have hj (j : Fin m) : j ∈ J ↔ j ∉ Set.range left ∧ j ∉ Set.range right := by
    simp [J, Set.mem_range]
  have hJ : 2*k + J.card = m := by
    have hdis' : Disjoint (Finset.univ.image left) (Finset.univ.image right) := by
      apply Finset.disjoint_left.mpr
      intro j hj₁ hj₂
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj₁
      obtain ⟨l, _, hl'⟩ := Finset.mem_image.mp hj₂
      exact Set.disjoint_left.mp hdis ⟨i, hi⟩ ⟨l, hl'⟩
    have hcount := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.image left ∪ Finset.univ.image right))
    rw [Finset.card_union_of_disjoint hdis', Finset.card_image_of_injective _ left.injective,
      Finset.card_image_of_injective _ right.injective, Finset.card_univ, Finset.card_fin] at hcount
    simp only [Fintype.card_fin] at hcount
    change J.card + (k+k) = m at hcount
    omega
  let labels (i : Fin k) := F.image (fun y => decoder y (rows i))
  let C := Fintype.piFinset labels
  have hC : C.card ≤ 2^k := by
    rw [Fintype.card_piFinset]
    simpa using Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => hcap (rows i))
  let I := ArbitraryAffineEnergy.interval 5 2
  let restBox : Finset (↑J → ZMod 5) := Fintype.piFinset (fun _ => I)
  have hrest : restBox.card = 2^J.card := by
    simp [restBox, I, Fintype.card_piFinset, ArbitraryAffineEnergy.card_interval (by decide : 2 ≤ 5)]
  let centered (y : Word 5 m) : Word 5 m := y-s
  have hcenter (y : Word 5 m) (hy : y ∈ F) (j : Fin m) : centered y j ∈ I :=
    Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hwindow y hy j), ZMod.natCast_zmod_val _⟩
  let rest (y : Word 5 m) (j : ↑J) := centered y j.val
  have hmaps : (F : Set (Word 5 m)).MapsTo rest restBox := fun y hy =>
    Fintype.mem_piFinset.mpr (fun j => hcenter y hy j.val)
  let u (y : Word 5 m) (i : Fin k) := centered y (left i)
  let v (y : Word 5 m) (i : Fin k) := centered y (right i)
  let fill (w : ↑J → ZMod 5) : Word 5 m := fun j => if h : j ∈ J then w ⟨j,h⟩ else 0
  have split (y : Word 5 m) : centered y =
      fill (rest y) + (ArbitraryAffine.onColumns left (u y) + ArbitraryAffine.onColumns right (v y)) := by
    funext j
    simp only [Pi.add_apply]
    by_cases h₁ : j ∈ Set.range left
    · obtain ⟨i, rfl⟩ := h₁
      have hleft : left i ∈ Set.range left := ⟨i, rfl⟩
      have hright := Set.disjoint_left.mp hdis hleft
      have hnJ : left i ∉ J := fun h => ((hj (left i)).mp h).1 hleft
      simp [fill, hnJ, ArbitraryAffine.onColumns_zero_of_outside _ _ hright, u]
    · by_cases h₂ : j ∈ Set.range right
      · obtain ⟨i, rfl⟩ := h₂
        have hright : right i ∈ Set.range right := ⟨i, rfl⟩
        have hnJ : right i ∉ J := fun h => ((hj (right i)).mp h).2 hright
        simp [fill, hnJ, ArbitraryAffine.onColumns_zero_of_outside _ _ h₁, v]
      · have hmJ := (hj j).mpr ⟨h₁, h₂⟩
        simp [fill, hmJ, ArbitraryAffine.onColumns_zero_of_outside _ _ h₁,
          ArbitraryAffine.onColumns_zero_of_outside _ _ h₂, rest]
  have hfiber (w : ↑J → ZMod 5) :
      (F.filter fun y => rest y = w).card * 8^k ≤ 7^k * 2^(2*k) := by
    let z : Word 5 k := fun i => (a + T.mulVecLin (fill w)) (rows i)
    let box := ArbitraryAffineEnergy.intervalBox 5 2 k
    let G := (box ×ˢ box).filter (fun ab => z + (L ab.1 + R ab.2) ∈ C)
    have hc : (F.filter fun y => rest y = w).card ≤ G.card := by
      apply Finset.card_le_card_of_injOn (fun y => (u y, v y))
      · intro y hy
        obtain ⟨hyF, hyw⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr (fun i => hcenter y hyF (left i)),
            Fintype.mem_piFinset.mpr (fun i => hcenter y hyF (right i))⟩, ?_⟩
        have hrow (i : Fin k) : decoder y (rows i) = (z + (L (u y) + R (v y))) i := by
          rw [hdec y hyF]
          change (a + T.mulVecLin (centered y)) (rows i) = _
          rw [split y, hyw]
          simp only [map_add, Pi.add_apply, z, L, R,
            ArbitraryAffineMatrix.minorEquiv_apply, minor_onColumns T rows]
          abel
        apply Fintype.mem_piFinset.mpr
        intro i
        rw [← hrow]
        exact Finset.mem_image.mpr ⟨y, hyF, rfl⟩
      · intro y hy y' hy' he
        have h₁ : u y = u y' := congrArg Prod.fst he
        have h₂ : v y = v y' := congrArg Prod.snd he
        have hz : centered y = centered y' := by
          rw [split y, split y', (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hy').2, h₁, h₂]
        exact (sub_left_inj).mp hz
    have he := ArbitraryAffineEnergy.two_blocks_preimage (p := 5) (q := 2)
      (by decide) (by decide) L.toAddEquiv R.toAddEquiv C hC z
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hc).trans he
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ restBox, 7^k * 2^(2*k) := Finset.sum_le_sum (fun w _ => hfiber w)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hrest]
      change 2^J.card * (7^k * 2^(2*k)) = _
      rw [← congrArg (fun t : ℕ => 2 ^ t) hJ, pow_add]
      ring

/-- Fixed-window component of the pentagon common-chord contraction. -/
theorem pentagon_fixed_window_energy {n m k : ℕ} (B : Finset (Word 5 m)) (a : Word 5 n)
    (g : UnaryTerms 5 n m) (s : Word 5 m) (hminor : HasCommonChordMinors g s k)
    (hcap : ∀ i, ((ArbitraryAffine.restricted B (fun y => y) 2 s).image
      (fun y => unaryDecoder a g y i)).card ≤ 2) :
    (ArbitraryAffine.restricted B (fun y => y) 2 s).card * 8^k ≤ 2^m * 7^k := by
  obtain ⟨rows, left, right, hd, hl, hr⟩ := hminor
  exact window_energy _ s (unaryDecoder a g) (unaryDecoder a g s) (chordMatrix g s)
    rows left right hd hl hr (fun _ hy => (ArbitraryAffine.mem_restricted.mp hy).2)
    (fun y hy => unaryDecoder_on_window a g s y (ArbitraryAffine.mem_restricted.mp hy).2) hcap

theorem chart_row_cap {n m : ℕ} {D : Finset (Word 5 n)} {b : Domain D → Word 5 m}
    {o : Domain D → Fin m → ℝ} (h : QuadraticInverse.Preserves 2 b o)
    (a : Word 5 n) (g : UnaryTerms 5 n m) (hdec : ∀ x, unaryDecoder a g (b x) = x.val)
    (s : Word 5 m) (i : Fin n) :
    ((ArbitraryAffine.restricted (Finset.univ.image b) (fun y => y) 2 s).image
      (fun y => unaryDecoder a g y i)).card ≤ 2 := by
  classical
  apply ArbitraryAffine.oneLetterClique_card (by decide) (by decide)
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨huB, huW⟩ := ArbitraryAffine.mem_restricted.mp hu
  obtain ⟨hvB, hvW⟩ := ArbitraryAffine.mem_restricted.mp hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hvB
  rw [hdec x, hdec y]
  by_contra! hd
  obtain ⟨j, hj⟩ := h.2 x y ⟨i, hd⟩
  exact ArbitraryAffine.window_not_separated (huW j) (hvW j) (h.1 x j) (h.1 y j) hj

end RelabeledInverse

#print axioms RelabeledInverse.unaryDecoder_on_window
#print axioms RelabeledInverse.pentagon_fixed_window_energy
#print axioms RelabeledInverse.chart_row_cap
