import Cycle04Proof

open scoped BigOperators

namespace Emergent.FoldedCube.Rev2

section Square

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

private theorem end_add_self (A : Module.End K V) : A + A = 0 := by
  ext x
  change A x + A x = 0
  rw [← two_smul K, CharTwo.two_eq_zero, zero_smul]

private theorem end_add_square (A B : Module.End K V) (h : Commute A B) :
    (A + B) * (A + B) = A * A + B * B := by
  rw [add_mul, mul_add, mul_add, ← h.eq]
  calc
    A * A + A * B + (A * B + B * B) =
      A * A + B * B + (A * B + A * B) := by abel
    _ = _ := by rw [end_add_self, add_zero]

omit [CharP K 2] in
private theorem commute_end_sum {ι : Type*} (s : Finset ι)
    (A : Module.End K V) (B : ι → Module.End K V)
    (h : ∀ i ∈ s, Commute A (B i)) :
    Commute A (∑ i ∈ s, B i) := by
  classical
  unfold Commute SemiconjBy
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

private theorem end_sum_square {ι : Type*} (s : Finset ι)
    (A : ι → Module.End K V) (h : ∀ i j, Commute (A i) (A j)) :
    (∑ i ∈ s, A i) * (∑ i ∈ s, A i) = ∑ i ∈ s, A i * A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      end_add_square _ _ (commute_end_sum s (A i) A fun j _ => h i j), ih]

end Square

def weightedShift (k : ℕ) (K : Type*) [Field K]
    (c : K) (s : Vertex k) : Module.End K (Vertex k → K) :=
  LinearMap.pi fun v => c • readAt k K (v + s)

@[simp] theorem weightedShift_apply (k : ℕ) (K : Type*) [Field K]
    (c : K) (s : Vertex k) (u : Vertex k → K) (v : Vertex k) :
    weightedShift k K c s u v = c * u (v + s) := by
  simp [weightedShift, readAt, smul_eq_mul]

theorem weightedShift_mul (k : ℕ) (K : Type*) [Field K]
    (c d : K) (s t : Vertex k) :
    weightedShift k K c s * weightedShift k K d t =
      weightedShift k K (c * d) (s + t) := by
  apply LinearMap.ext
  intro u
  funext v
  change weightedShift k K c s (weightedShift k K d t u) v = _
  simp [mul_assoc, add_assoc]

theorem weightedShift_commute (k : ℕ) (K : Type*) [Field K]
    (c d : K) (s t : Vertex k) :
    Commute (weightedShift k K c s) (weightedShift k K d t) := by
  show weightedShift k K c s * weightedShift k K d t =
    weightedShift k K d t * weightedShift k K c s
  rw [weightedShift_mul, weightedShift_mul, mul_comm c d, add_comm s t]

theorem weightedShift_zero (k : ℕ) (K : Type*) [Field K] (c : K) :
    weightedShift k K c 0 = c • (1 : Module.End K (Vertex k → K)) := by
  ext u v
  simp [smul_eq_mul]

theorem weightedShift_square (k : ℕ) (K : Type*) [Field K]
    (c : K) (s : Vertex k) :
    weightedShift k K c s * weightedShift k K c s =
      (c * c) • (1 : Module.End K (Vertex k → K)) := by
  have hs : s + s = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero (s i)
  rw [weightedShift_mul, hs, weightedShift_zero]

theorem fitting_as_shifts (k : ℕ) (K : Type*) [Field K]
    (a : Fin (2 * k) → K) (b : K) :
    fitting k K a b = 1 + (∑ i, weightedShift k K (a i) (step k i)) +
      weightedShift k K b (antipode k) := by
  ext u v
  simp [fitting_apply_native, Finset.sum_apply]

theorem fitting_square (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (a : Fin (2 * k) → K) (b : K) :
    fitting k K a b * fitting k K a b =
      (1 + (∑ i, a i) + b)^2 • (1 : Module.End K (Vertex k → K)) := by
  let A := fun i : Fin (2 * k) => weightedShift k K (a i) (step k i)
  let B := weightedShift k K b (antipode k)
  rw [fitting_as_shifts]
  change (1 + (∑ i, A i) + B) * (1 + (∑ i, A i) + B) = _
  have hB : Commute B (∑ i, A i) :=
    commute_end_sum _ B A fun i _ => weightedShift_commute k K b (a i) _ _
  rw [end_add_square _ _ ((Commute.one_left B).add_left hB.symm),
    end_add_square _ _ (Commute.one_left _),
    end_sum_square _ A (fun i j => weightedShift_commute k K (a i) (a j) _ _)]
  simp only [A, B, one_mul, weightedShift_square, ← Finset.sum_smul]
  have hc : (1 + (∑ i, a i) + b)^2 = 1 + (∑ i, a i * a i) + b * b := by
    rw [CharTwo.add_sq, CharTwo.add_sq, CharTwo.sum_sq, one_pow]
    simp only [pow_two]
  rw [hc, add_smul, add_smul, one_smul]

theorem scalar_dimension_of_nonzero_augmentation (k : ℕ) (K : Type*) [Field K] [CharP K 2]
    (a : Fin (2 * k) → K) (b : K) (hc : 1 + (∑ i, a i) + b ≠ 0) :
    Module.finrank K (storageSpace k K a b) = 0 := by
  apply finrank_ker_eq_zero_of_square_ne_zero_scalar
      (fitting k K a b) _ (pow_ne_zero 2 hc)
  intro u
  exact DFunLike.congr_fun (fitting_square k K a b) u

theorem scalar_dimension_lower_of_zero_augmentation (k : ℕ) (K : Type*)
    [Field K] [CharP K 2] (a : Fin (2 * k) → K) (b : K)
    (hc : 1 + (∑ i, a i) + b = 0) :
    2 ^ (2 * k) ≤ 2 * Module.finrank K (storageSpace k K a b) := by
  have hsq : fitting k K a b * fitting k K a b = 0 := by
    rw [fitting_square, hc, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]
  have h := finrank_le_two_mul_ker_of_square_zero (fitting k K a b)
    (fun u => DFunLike.congr_fun hsq u)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hcard : Fintype.card (Vertex k) = 2 ^ (2 * k) := by
    simp [Vertex]
  rw [hcard] at h
  exact h

#print axioms fitting_as_shifts
#print axioms weightedShift_square
#print axioms end_sum_square
#print axioms fitting_square
#print axioms scalar_dimension_of_nonzero_augmentation
#print axioms scalar_dimension_lower_of_zero_augmentation

end Emergent.FoldedCube.Rev2
