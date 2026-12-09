import ArbitraryAffineInformation

namespace ArbitraryAffine

theorem rectangular_arithmetic {p q a n m r d K₀ : ℕ} (hn : r + d = n)
    (hm : r ≤ m) (hfiber : a ≤ p^r * q^d)
    (hsquare : (a * q^(m-r))^K₀ * p^n ≤ p^(K₀*n) * (p^(m-r))^K₀) :
    a^(2*K₀) * p^n * q^(K₀*m) ≤ p^(K₀*(n+m)) * q^(K₀*n) := by
  have hpow := Nat.pow_le_pow_left hfiber K₀
  have hprod := Nat.mul_le_mul hpow hsquare
  have hfinal := Nat.mul_le_mul_right (q^(r*K₀)) hprod
  have hqm : K₀*m = (m-r)*K₀ + r*K₀ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hm, Nat.mul_comm]
  have hpn : K₀*(n+m) = r*K₀ + K₀*n + (m-r)*K₀ := by
    calc
      K₀*(n+m) = K₀*n + ((m-r)+r)*K₀ := by rw [Nat.sub_add_cancel hm]; ring
      _ = _ := by ring
  have hqn : K₀*n = d*K₀ + r*K₀ := by rw [← hn]; ring
  calc
    a^(2*K₀) * p^n * q^(K₀*m) =
        (a^K₀ * ((a * q^(m-r))^K₀ * p^n)) * q^(r*K₀) := by
      rw [hqm, pow_add, pow_mul, mul_pow, ← pow_mul q]
      ring
    _ ≤ ((p^r * q^d)^K₀ * (p^(K₀*n) * (p^(m-r))^K₀)) * q^(r*K₀) := hfinal
    _ = p^(K₀*(n+m)) * q^(K₀*n) := by
      rw [show p^(K₀*(n+m)) = p^(r*K₀) * p^(K₀*n) * p^((m-r)*K₀) by rw [hpn, pow_add, pow_add],
        hqn, pow_add, mul_pow]
      simp only [← pow_mul]
      ring

/-- Conditional rectangular theorem, using the supplied invertible square bound. -/
theorem rectangular_of_square (square : squareStatement) : rectangularStatement := by
  intro p q n m inst hq hpq D b L offset h
  classical
  let r := Module.finrank (ZMod p) (LinearMap.range L)
  let d := Module.finrank (ZMod p) (LinearMap.ker L)
  have hn : r + d = n := rank_add_kernel L
  have hm : r ≤ m := rank_le_width L
  have hfiber := rank_fiber_clique_bound hq hpq D b L offset h
  obtain ⟨old, new, L', he⟩ := select_and_complete L
  let J := Finset.univ \ Finset.univ.image old
  have hj : J.card = m-r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ old.injective]
    simp [r]
  obtain ⟨E, hED, hc, hs⟩ := exists_windowed_domain (show q ≤ p by omega) h J
  let b' : Word p n := fun i =>
    if hi : i ∈ Set.range new then b (old hi.choose) else 0
  have hb (i : Fin r) : b' (new i) = b (old i) := by
    have hi : new i ∈ Set.range new := ⟨i, rfl⟩
    change (if hi : new i ∈ Set.range new then b (old hi.choose) else 0) = b (old i)
    rw [dite_eq_left hi, new.injective hi.choose_spec]
  have hbin (x : Domain E) (i : Fin r) : bin b' L'.toLinearMap x (new i) =
      bin b L (includeDomain hED x) (old i) := by
    change b' (new i) + L' x.val (new i) = b (old i) + L x.val (old i)
    rw [hb, he]
  have hsel (x y : Domain E) (hxy : NativeDistinguishable q x.val y.val) :
      ∃ i : Fin r, Separated p q
        (position b L offset (includeDomain hED x) (old i))
        (position b L offset (includeDomain hED y) (old i)) := by
    obtain ⟨j, hj, hj'⟩ := hs x y hxy
    have hj'' : j ∈ Finset.univ.image old := by
      by_contra hnot
      exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj''
    exact ⟨i, hj'⟩
  obtain ⟨off', hpres, _⟩ := preserves_completed_outputs h hED old new b' L'.toLinearMap hbin hsel
  have hsq := square p q n hq hpq E b' L' off' hpres
  rw [hj] at hc
  apply rectangular_arithmetic hn hm hfiber
  calc
    _ ≤ (E.card * p^(m-r))^(K p) * p^n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = (E.card^(K p) * p^n) * (p^(m-r))^(K p) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hsq

end ArbitraryAffine
