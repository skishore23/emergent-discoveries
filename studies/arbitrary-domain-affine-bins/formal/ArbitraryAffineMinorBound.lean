import ArbitraryAffineRestrictions
import CountingEnergy

open scoped BigOperators

namespace ArbitraryAffine

variable {p n k : ℕ} [Fact (Nat.Prime p)]

noncomputable def onColumns (c : Fin k ↪ Fin n) (u : Word p k) : Word p n :=
  fun j => if h : j ∈ Set.range c then u h.choose else 0

@[simp] theorem onColumns_apply (c : Fin k ↪ Fin n) (u : Word p k) (i : Fin k) :
    onColumns c u (c i) = u i := by
  classical
  have h : c i ∈ Set.range c := ⟨i, rfl⟩
  rw [onColumns, dite_eq_left h, c.injective h.choose_spec]

theorem onColumns_zero_of_outside (c : Fin k ↪ Fin n) (u : Word p k) {j}
    (h : j ∉ Set.range c) : onColumns c u j = 0 := by
  classical
  exact dite_eq_right h

noncomputable def onColumnsLinear (c : Fin k ↪ Fin n) :
    Word p k →ₗ[ZMod p] Word p n where
  toFun := onColumns c
  map_add' x y := by
    classical
    funext j
    by_cases hj : j ∈ Set.range c
    · simp only [onColumns, dite_eq_left hj, Pi.add_apply]
    · simp [onColumns_zero_of_outside c _ hj]
  map_smul' a x := by
    classical
    funext j
    by_cases hj : j ∈ Set.range c
    · simp only [onColumns, dite_eq_left hj, Pi.smul_apply, RingHom.id_apply]
    · simp [onColumns_zero_of_outside c _ hj]

noncomputable def minorLinearMap (T : Word p n →ₗ[ZMod p] Word p n)
    (rows cols : Fin k ↪ Fin n) : Word p k →ₗ[ZMod p] Word p k :=
  LinearMap.pi (fun i => (LinearMap.proj (rows i)).comp (T.comp (onColumnsLinear cols)))

/-- The two common-row minors of the inverse bin map, represented as linear
equivalences on their column and row coordinates. -/
structure MinorPair (T : Word p n →ₗ[ZMod p] Word p n) (k : ℕ) where
  rows : Fin k ↪ Fin n
  left : Fin k ↪ Fin n
  right : Fin k ↪ Fin n
  disjoint : Disjoint (Set.range left) (Set.range right)
  leftEquiv : Word p k ≃ₗ[ZMod p] Word p k
  rightEquiv : Word p k ≃ₗ[ZMod p] Word p k
  left_apply : ∀ u i, T (onColumns left u) (rows i) = leftEquiv u i
  right_apply : ∀ u i, T (onColumns right u) (rows i) = rightEquiv u i

noncomputable def MinorPair.ofBijective {T : Word p n →ₗ[ZMod p] Word p n}
    (rows left right : Fin k ↪ Fin n) (h : Disjoint (Set.range left) (Set.range right))
    (hl : Function.Bijective (minorLinearMap T rows left))
    (hr : Function.Bijective (minorLinearMap T rows right)) : MinorPair T k where
  rows := rows
  left := left
  right := right
  disjoint := h
  leftEquiv := LinearEquiv.ofBijective _ hl
  rightEquiv := LinearEquiv.ofBijective _ hr
  left_apply := fun _ _ => rfl
  right_apply := fun _ _ => rfl

private theorem window_minor_bound {q : ℕ} (hq : 2 ≤ q) (hpq : 2*q < p)
    (D : Finset (Word p n)) (b : Word p n) (L : Word p n ≃ₗ[ZMod p] Word p n)
    (offset : Domain D → Fin n → ℝ) (h : Preserves q b L.toLinearMap offset)
    (M : MinorPair L.symm.toLinearMap k) (s : Word p n) :
    8^k * (restricted D (fun x => b + L x) q s).card ≤ 7^k * q^n := by
  classical
  let F := restricted D (fun x => b + L x) q s
  have hFD : F ⊆ D := fun _ hx => (mem_restricted.mp hx).1
  have hw (x : Domain F) (j : Fin n) :
      InWindow q (s j) (bin b L.toLinearMap (includeDomain hFD x) j) :=
    (mem_restricted.mp x.property).2 j
  have hcl := clique_of_full_windows h hFD s hw
  let labels (i : Fin k) := F.image (fun x => x (M.rows i))
  have hlabels (i : Fin k) : (labels i).card ≤ q := by
    apply oneLetterClique_card (by omega) hpq
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.lt_of_not_ge (fun hd => hcl ⟨u, hu⟩ ⟨v, hv⟩ ⟨M.rows i, hd⟩)
  let C := Fintype.piFinset labels
  have hC : C.card ≤ q^k := by
    rw [Fintype.card_piFinset]
    simpa using Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) => hlabels i)
  let R := {j : Fin n // j ∉ Set.range M.left ∧ j ∉ Set.range M.right}
  let col : Fin k ⊕ (Fin k ⊕ R) → Fin n :=
    Sum.elim M.left (Sum.elim M.right Subtype.val)
  have hcol : Function.Bijective col := by
    constructor
    · intro x y he
      rcases x with i | (j | r) <;> rcases y with i' | (j' | r')
      · exact congrArg Sum.inl (M.left.injective he)
      · exact (Set.disjoint_left.mp M.disjoint ⟨i, rfl⟩ ⟨j', he.symm⟩).elim
      · exact (r'.property.1 ⟨i, he⟩).elim
      · exact (Set.disjoint_left.mp M.disjoint ⟨i', rfl⟩ ⟨j, he⟩).elim
      · exact congrArg (fun x => Sum.inr (Sum.inl x)) (M.right.injective he)
      · exact (r'.property.2 ⟨j, he⟩).elim
      · exact (r.property.1 ⟨i', he.symm⟩).elim
      · exact (r.property.2 ⟨j', he.symm⟩).elim
      · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext he)
    · intro j
      by_cases h₁ : j ∈ Set.range M.left
      · obtain ⟨i, rfl⟩ := h₁
        exact ⟨Sum.inl i, rfl⟩
      · by_cases h₂ : j ∈ Set.range M.right
        · obtain ⟨i, rfl⟩ := h₂
          exact ⟨Sum.inr (Sum.inl i), rfl⟩
        · exact ⟨Sum.inr (Sum.inr ⟨j, h₁, h₂⟩), rfl⟩
  let _ : Fintype R := Fintype.ofFinite R
  have hn : 2*k + Fintype.card R = n := by
    have hh := Fintype.card_congr (Equiv.ofBijective col hcol)
    simp only [Fintype.card_sum, Fintype.card_fin] at hh
    omega
  let restBox : Finset (R → ZMod p) :=
    Fintype.piFinset (fun _ => ArbitraryAffineEnergy.interval p q)
  have hr : restBox.card = q ^ Fintype.card R := by
    simp [restBox, Fintype.card_piFinset, ArbitraryAffineEnergy.card_interval (show q ≤ p by omega)]
  let y (x : Word p n) : Word p n := b + L x - s
  let rest (x : Word p n) (j : R) := y x j.val
  have hy (x : Word p n) (hx : x ∈ F) (i : Fin n) :
      y x i ∈ ArbitraryAffineEnergy.interval p q := by
    have hd : (y x i).val < q := hw ⟨x, hx⟩ i
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hd, ZMod.natCast_zmod_val _⟩
  have hm : (F : Set (Word p n)).MapsTo rest restBox := fun x hx =>
    Fintype.mem_piFinset.mpr (fun j => hy x hx j.val)
  let u (x : Word p n) (i : Fin k) := y x (M.left i)
  let v (x : Word p n) (i : Fin k) := y x (M.right i)
  let fill (r : R → ZMod p) : Word p n := fun j =>
    if hh : j ∉ Set.range M.left ∧ j ∉ Set.range M.right then r ⟨j, hh⟩ else 0
  have split (x : Word p n) : y x =
      fill (rest x) + (onColumns M.left (u x) + onColumns M.right (v x)) := by
    funext j
    obtain ⟨t, rfl⟩ := hcol.2 j
    rcases t with i | (i | r)
    · change y x (M.left i) = fill (rest x) (M.left i) +
        (onColumns M.left (u x) (M.left i) + onColumns M.right (v x) (M.left i))
      have hl : M.left i ∈ Set.range M.left := ⟨i, rfl⟩
      have hrr : M.left i ∉ Set.range M.right := Set.disjoint_left.mp M.disjoint hl
      simp [fill, onColumns_zero_of_outside _ _ hrr, u]
    · change y x (M.right i) = fill (rest x) (M.right i) +
        (onColumns M.left (u x) (M.right i) + onColumns M.right (v x) (M.right i))
      have hrr : M.right i ∈ Set.range M.right := ⟨i, rfl⟩
      have hl : M.right i ∉ Set.range M.left := Set.disjoint_left.mp M.disjoint.symm hrr
      simp [fill, onColumns_zero_of_outside _ _ hl, v]
    · change y x r.val = fill (rest x) r.val +
        (onColumns M.left (u x) r.val + onColumns M.right (v x) r.val)
      rw [onColumns_zero_of_outside _ _ r.property.1, onColumns_zero_of_outside _ _ r.property.2]
      simp only [add_zero, fill, dite_eq_left r.property]
      rfl
  have fiberBound (r : R → ZMod p) :
      8^k * (F.filter fun x => rest x = r).card ≤ 7^k * q^(2*k) := by
    let z : Word p k := fun i => L.symm (s - b + fill r) (M.rows i)
    let box := ArbitraryAffineEnergy.intervalBox p q k
    let G := (box ×ˢ box).filter
      (fun ab => z + (M.leftEquiv ab.1 + M.rightEquiv ab.2) ∈ C)
    have hc : (F.filter fun x => rest x = r).card ≤ G.card := by
      apply Finset.card_le_card_of_injOn (fun x => (u x, v x))
      · intro x hx
        obtain ⟨hxF, hxr⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr (fun i => hy x hxF (M.left i)),
           Fintype.mem_piFinset.mpr (fun i => hy x hxF (M.right i))⟩, ?_⟩
        have heq : x = L.symm (s - b + y x) := by
          have hlin : s - b + y x = L x := by dsimp [y]; abel
          rw [hlin, L.symm_apply_apply]
        have hcoord (i : Fin k) :
            x (M.rows i) = (z + (M.leftEquiv (u x) + M.rightEquiv (v x))) i := by
          conv_lhs => rw [heq, split x, hxr, ← add_assoc]
          simp only [map_add, Pi.add_apply, z]
          rw [← LinearEquiv.coe_coe L.symm, M.left_apply, M.right_apply]
        apply Fintype.mem_piFinset.mpr
        intro i
        rw [← hcoord]
        exact Finset.mem_image.mpr ⟨x, hxF, rfl⟩
      · intro x hx x' hx' he
        obtain ⟨_, hx⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx'
        have hh : y x = y x' := by
          have hu : u x = u x' := congrArg Prod.fst he
          have hv : v x = v x' := congrArg Prod.snd he
          rw [split x, split x', hx, hx', hu, hv]
        apply L.injective
        have heq := congrArg (fun w : Word p n => w + s - b) hh
        simpa [y, add_comm b] using heq
    exact (Nat.mul_le_mul_left _ hc).trans
      (ArbitraryAffineEnergy.two_blocks_preimage hq hpq
        M.leftEquiv.toAddEquiv M.rightEquiv.toAddEquiv C hC z)
  change 8^k * F.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hm, Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ restBox, (7^k * q^(2*k)) := Finset.sum_le_sum (fun r _ => fiberBound r)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hr, ← hn, pow_add]
      ac_rfl

theorem minor_product_window_bound {q : ℕ} (hq : 2 ≤ q) (hpq : 2*q < p)
    (D : Finset (Word p n)) (b : Word p n) (L : Word p n ≃ₗ[ZMod p] Word p n)
    (offset : Domain D → Fin n → ℝ) (h : Preserves q b L.toLinearMap offset)
    (M : MinorPair L.symm.toLinearMap k) :
    8^k * D.card ≤ 7^k * p^n := by
  classical
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Word p n)))
    (fun s _ => window_minor_bound hq hpq D b L offset h M s)
  rw [← Finset.mul_sum, sum_restricted_card (show q ≤ p by omega), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hh
  have he : Fintype.card (Word p n) = p^n := by simp [Word, ZMod.card]
  rw [he, Fintype.card_fin] at hh
  change 8 ^ k * (D.card * q ^ n) ≤ p ^ n * (7 ^ k * q ^ n) at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < q by omega) (n := n))
  convert hh using 1 <;> ring

end ArbitraryAffine
