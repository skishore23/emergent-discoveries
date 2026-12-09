import TraceShiftAlgebra

namespace TraceShiftRelay

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {c : K}
variable {r k : ℕ}

def Flat (p : ℕ) (c : K) (x : Fin (r + 1) → K) : Prop :=
  ∀ i, slope p c (x i) = slope p c (x 0)

/-- A flat row vector represents its line canonically when its first entry is zero. -/
def Canonical (p : ℕ) (c : K) (x : Fin (r + 1) → K) : Prop :=
  Flat p c x → x 0 = 0

def Constant (y : Fin (k + 1) → K) : Prop := ∀ j, y j = y 0

omit [Fact p.Prime] [CharP K p] in
theorem output_eq_entry {x z : Fin r → K} {y v : Fin k → K}
    (he : output (localTable p c) (x, y) = output (localTable p c) (z, v))
    (i : Fin r) (j : Fin k) :
    slope p c (x i) * y j + x i = slope p c (z i) * v j + z i :=
  congrFun (congrFun he i) j

theorem canonical_unique (hn : ∀ t : K, slope p c t ≠ 0)
    {x z : Fin (r + 1) → K} {y v : Fin (k + 1) → K}
    (hx : Canonical p c x) (hz : Canonical p c z) (hy : ¬ Constant y)
    (he : output (localTable p c) (x, y) = output (localTable p c) (z, v)) :
    x = z ∧ y = v := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ y 0 := by simpa [Constant] using hy
  have hdiff (i : Fin (r + 1)) :
      slope p c (x i) * (y j - y 0) = slope p c (z i) * (v j - v 0) := by
    linear_combination output_eq_entry he i j - output_eq_entry he i 0
  have hv : v j - v 0 ≠ 0 := by
    intro h
    have hd := hdiff 0
    rw [h, mul_zero] at hd
    exact (mul_ne_zero (hn _) (sub_ne_zero.mpr hj)) hd
  let m := (y j - y 0) / (v j - v 0)
  have hs (i : Fin (r + 1)) : slope p c (z i) = m * slope p c (x i) := by
    dsimp [m]
    rw [div_mul_eq_mul_div, eq_div_iff hv]
    linear_combination -(hdiff i)
  let h := y 0 - m * v 0
  have hshift (i : Fin (r + 1)) : z i = x i + h * slope p c (x i) := by
    have hi := output_eq_entry he i 0
    rw [hs i] at hi
    dsimp [h]
    linear_combination -hi
  have hh : h = 0 := by
    by_cases hf : Flat p c x
    · have hzf : Flat p c z := fun i => by rw [hs i, hs 0, hf i]
      have he0 := hshift 0
      rw [hx hf, hz hzf, zero_add] at he0
      exact (mul_eq_zero.mp he0.symm).resolve_right (hn _)
    · obtain ⟨i, hi⟩ : ∃ i, slope p c (x i) ≠ slope p c (x 0) := by
        simpa [Flat] using hf
      exact shift_rigid hn hi (by rw [← hshift i, hs i]) (by rw [← hshift 0, hs 0])
  have hxz : x = z := by
    funext i
    simpa [hh] using (hshift i).symm
  subst z
  refine ⟨rfl, funext fun l => ?_⟩
  exact mul_left_cancel₀ (hn (x 0)) (add_right_cancel (output_eq_entry he 0 l))

theorem normalize (hn : ∀ t : K, slope p c t ≠ 0)
    (x : Fin (r + 1) → K) (y : Fin k → K) :
    ∃ z : Fin (r + 1) → K, ∃ v : Fin k → K, Canonical p c z ∧
      output (localTable p c) (z, v) = output (localTable p c) (x, y) := by
  classical
  by_cases hf : Flat p c x
  · let z : Fin (r + 1) → K := fun i => x i - x 0
    let v : Fin k → K := fun j => (slope p c (x 0) * y j + x 0) / c
    have hc : c ≠ 0 := by
      simpa [slope, zero_pow (Fact.out : p.Prime).ne_zero] using hn 0
    refine ⟨z, v, fun _ => sub_self _, ?_⟩
    funext i j
    change slope p c (x i - x 0) * ((slope p c (x 0) * y j + x 0) / c) +
      (x i - x 0) = slope p c (x i) * y j + x i
    rw [slope_sub, hf i]
    have hd : slope p c (x 0) - ((x 0) ^ p - x 0) = c := by unfold slope; ring
    rw [hd, mul_div_cancel₀ _ hc]
    ring
  · exact ⟨x, y, fun h => (hf h).elim, rfl⟩

end TraceShiftRelay
