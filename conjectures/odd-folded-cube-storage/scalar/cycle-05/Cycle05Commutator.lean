import Cycle04ScalarSquare

open scoped BigOperators

namespace Emergent.FoldedCube.Rev2

section Algebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def anti (F P : Module.End K V) : Module.End K V := F * P + P * F

theorem anti_add (F G P : Module.End K V) :
    anti (F + G) P = anti F P + anti G P := by
  unfold anti
  rw [add_mul, mul_add]
  abel

theorem anti_sum {ι : Type*} (s : Finset ι) (F : ι → Module.End K V)
    (P : Module.End K V) :
    anti (∑ j ∈ s, F j) P = ∑ j ∈ s, anti (F j) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anti]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, anti_add, ih]

theorem range_eq_ker_of_anti_square (F P : Module.End K V)
    (hF : F * F = 0) (c : K) (hc : c ≠ 0)
    (hB : anti F P * anti F P = c • 1) :
    F.range = F.ker := by
  let B := anti F P
  have hcomm : F * B = B * F := by
    change F * (F * P + P * F) = (F * P + P * F) * F
    rw [mul_add, add_mul, ← mul_assoc F F P, mul_assoc P F F, hF,
      zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hF y)
  · intro x hx
    have hx0 := LinearMap.mem_ker.mp hx
    let y := c⁻¹ • B x
    have hFy : F y = 0 := by
      have hh : F (B x) = B (F x) := DFunLike.congr_fun hcomm x
      simp [y, hh, hx0]
    have hBy : B y = x := by
      have hh : B (B x) = c • x := DFunLike.congr_fun hB x
      simp [y, hh, smul_smul, inv_mul_cancel₀ hc]
    refine ⟨P y, ?_⟩
    have he : B y = F (P y) + P (F y) := rfl
    rw [hFy, map_zero, add_zero, hBy] at he
    exact he.symm

end Algebra

def bitCast (K : Type*) [Field K] [CharP K 2] : ZMod 2 →+* K :=
  ZMod.castHom dvd_rfl K

def bitProjector (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (i : Fin (2 * k)) : Module.End K (Vertex k → K) :=
  LinearMap.pi fun v => bitCast K (v i) • readAt k K v

@[simp] theorem bitProjector_apply (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (i : Fin (2 * k)) (u : Vertex k → K) (v : Vertex k) :
    bitProjector k K i u v = bitCast K (v i) * u v := by
  simp [bitProjector, readAt, smul_eq_mul]

theorem anti_weightedShift (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (i : Fin (2 * k)) (c : K) (s : Vertex k) :
    anti (weightedShift k K c s) (bitProjector k K i) =
      weightedShift k K (c * bitCast K (s i)) s := by
  apply LinearMap.ext
  intro u
  funext v
  change weightedShift k K c s (bitProjector k K i u) v +
    bitProjector k K i (weightedShift k K c s u) v = _
  simp only [weightedShift_apply, bitProjector_apply, Pi.add_apply, map_add]
  calc
    c * ((bitCast K (v i) + bitCast K (s i)) * u (v + s)) +
        bitCast K (v i) * (c * u (v + s)) =
      c * ((bitCast K (v i) + bitCast K (v i)) + bitCast K (s i)) * u (v + s) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

theorem anti_fitting (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (a : Fin (2 * k) → K) (b : K) (i : Fin (2 * k)) :
    anti (fitting k K a b) (bitProjector k K i) =
      weightedShift k K (a i) (step k i) + weightedShift k K b (antipode k) := by
  classical
  rw [fitting_as_shifts, anti_add, anti_add, anti_sum]
  have hz : anti (1 : Module.End K (Vertex k → K)) (bitProjector k K i) = 0 := by
    apply LinearMap.ext
    intro u
    funext v
    change bitProjector k K i u v + bitProjector k K i u v = 0
    exact CharTwo.add_self_eq_zero _
  rw [hz, zero_add, anti_weightedShift]
  simp only [antipode, map_one, mul_one]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [anti_weightedShift]
    simp [step]
  · intro j _ hji
    rw [anti_weightedShift]
    have hij : i ≠ j := Ne.symm hji
    apply LinearMap.ext
    intro u
    funext v
    simp [step, hij]
  · simp

theorem anti_fitting_square (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (a : Fin (2 * k) → K) (b : K) (i : Fin (2 * k)) :
    anti (fitting k K a b) (bitProjector k K i) *
      anti (fitting k K a b) (bitProjector k K i) =
      (a i + b)^2 • (1 : Module.End K (Vertex k → K)) := by
  rw [anti_fitting]
  let A := weightedShift k K (a i) (step k i)
  let B := weightedShift k K b (antipode k)
  change (A + B) * (A + B) = _
  have h : A * B = B * A := (weightedShift_commute k K (a i) b _ _).eq
  have hz : A * B + A * B = 0 := by
    apply LinearMap.ext
    intro u
    funext v
    change (A * B) u v + (A * B) u v = 0
    exact CharTwo.add_self_eq_zero _
  calc
    (A + B) * (A + B) = A * A + B * B + (A * B + A * B) := by
      rw [add_mul, mul_add, mul_add, ← h]
      abel
    _ = _ := by
      rw [hz, add_zero]
      dsimp [A, B]
      rw [weightedShift_square, weightedShift_square, ← add_smul,
        CharTwo.add_sq, pow_two, pow_two]

theorem scalar_dimension_middle (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (hk : 2 ≤ k) (a : Fin (2 * k) → K) (b : K)
    (hc : 1 + (∑ i, a i) + b = 0) (hne : ∃ i, a i ≠ b) :
    Module.finrank K (storageSpace k K a b) = 2 ^ (2 * k - 1) := by
  obtain ⟨i, hi⟩ := hne
  have hab : a i + b ≠ 0 := by
    intro h
    apply hi
    calc
      a i = (a i + b) + b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = b := by rw [h, zero_add]
  have hf : fitting k K a b * fitting k K a b = 0 := by
    rw [fitting_square, hc, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]
  have hr := range_eq_ker_of_anti_square (fitting k K a b) (bitProjector k K i)
    hf _ (pow_ne_zero 2 hab) (anti_fitting_square k K a b i)
  have hd := LinearMap.finrank_range_add_finrank_ker (fitting k K a b)
  rw [hr, Module.finrank_fintype_fun_eq_card] at hd
  have hcard : Fintype.card (Vertex k) = 2 ^ (2 * k) := by simp [Vertex]
  rw [hcard] at hd
  have he : 2 * k = (2 * k - 1) + 1 := by omega
  conv at hd => rhs; rw [he, pow_succ]
  unfold storageSpace
  omega

private theorem even_const_sum (k : ℕ) (K : Type*) [Field K] [CharP K 2] (b : K) :
    (∑ _ : Fin (2 * k), b) = 0 := by
  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, CharTwo.two_eq_zero]

theorem scalarDimension_iff_uniform :
    ScalarDimension ↔ ∀ (k : ℕ), 2 ≤ k →
      ∀ (K : Type) [Field K] [CharP K 2],
        Module.finrank K (storageSpace k K (fun _ => 1) 1) =
          2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  classical
  unfold ScalarDimension
  constructor
  · intro h k hk K _ _
    have hh := h k hk K (fun _ => 1) 1
    rw [even_const_sum, add_zero, CharTwo.add_self_eq_zero] at hh
    simpa using hh
  · intro hu k hk K _ _ a b
    by_cases hc : 1 + (∑ i, a i) + b ≠ 0
    · rw [ite_eq_left hc]
      exact scalar_dimension_of_nonzero_augmentation k K a b hc
    · have hc0 : 1 + (∑ i, a i) + b = 0 := not_ne_iff.mp hc
      rw [ite_eq_right hc]
      by_cases hn : ∃ i, a i ≠ b
      · rw [ite_eq_left hn]
        exact scalar_dimension_middle k K hk a b hc0 hn
      · rw [ite_eq_right hn]
        have ha : a = fun _ => b := by
          funext i
          by_contra h
          exact hn ⟨i, h⟩
        have hb0 : 1 + b = 0 := by
          rw [ha, even_const_sum, add_zero] at hc0
          exact hc0
        have hb : b = 1 := by
          calc
            b = 1 + (1 + b) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
            _ = 1 := by rw [hb0, add_zero]
        rw [ha, hb]
        exact hu k hk K

#print axioms anti_weightedShift
#print axioms range_eq_ker_of_anti_square
#print axioms scalar_dimension_middle
#print axioms scalarDimension_iff_uniform

end Emergent.FoldedCube.Rev2
