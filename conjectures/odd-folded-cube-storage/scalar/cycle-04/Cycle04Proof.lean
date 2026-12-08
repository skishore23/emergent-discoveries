import TwoCosetStatement

open scoped BigOperators

namespace Emergent.FoldedCube.Rev2

theorem fitting_apply_native (k : ℕ) (K : Type*) [Field K]
    (a : Fin (2 * k) → K) (b : K) (u : Vertex k → K) (v : Vertex k) :
    fitting k K a b u v =
      u v + (∑ i, a i * u (v + step k i)) + b * u (v + antipode k) := by
  simp [fitting, readAt, LinearMap.sum_apply, smul_eq_mul]

theorem guardedFitting_apply_native (k : ℕ) (K : Type*) [Field K]
    (ell : Vertex k →ₗ[ZMod 2] ZMod 2)
    (a : ZMod 2 → Fin (2 * k) → K) (b : ZMod 2 → K)
    (u : Vertex k → K) (v : Vertex k) :
    guardedFitting k K ell a b u v =
      u v + (∑ i, a (ell v) i * u (v + step k i)) +
        b (ell v) * u (v + antipode k) := by
  simp [guardedFitting, readAt, LinearMap.sum_apply, smul_eq_mul]

theorem scalar_mem_storageSpace_iff (k : ℕ) (K : Type*) [Field K]
    (a : Fin (2 * k) → K) (b : K) (u : Vertex k → K) :
    u ∈ storageSpace k K a b ↔
      ∀ v, u v + (∑ i, a i * u (v + step k i)) +
        b * u (v + antipode k) = 0 := by
  rw [storageSpace, LinearMap.mem_ker]
  constructor
  · intro heq v
    rw [← fitting_apply_native, heq]
    rfl
  · intro h
    funext v
    exact (fitting_apply_native k K a b u v).trans (h v)

theorem guardedFitting_const (k : ℕ) (K : Type*) [Field K]
    (ell : Vertex k →ₗ[ZMod 2] ZMod 2)
    (a : Fin (2 * k) → K) (b : K) :
    guardedFitting k K ell (fun _ => a) (fun _ => b) = fitting k K a b := by
  rfl

theorem finrank_ker_eq_zero_of_square_ne_zero_scalar
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (c : K) (hc : c ≠ 0)
    (hsq : ∀ x, f (f x) = c • x) :
    Module.finrank K f.ker = 0 := by
  have hker : f.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx0 := LinearMap.mem_ker.mp hx
    have hs := hsq x
    rw [hx0, map_zero] at hs
    have hxz : x = 0 := (smul_eq_zero.mp hs.symm).resolve_left hc
    simp [hxz]
  rw [hker]
  exact finrank_bot K V

theorem finrank_le_two_mul_ker_of_square_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : V →ₗ[K] V) (hsq : ∀ x, f (f x) = 0) :
    Module.finrank K V ≤ 2 * Module.finrank K f.ker := by
  have hle : f.range ≤ f.ker := by
    rintro x ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (hsq y)
  have hdim := Submodule.finrank_mono hle
  have hr := LinearMap.finrank_range_add_finrank_ker f
  omega

#print axioms fitting_apply_native
#print axioms guardedFitting_apply_native
#print axioms scalar_mem_storageSpace_iff
#print axioms guardedFitting_const
#print axioms finrank_ker_eq_zero_of_square_ne_zero_scalar
#print axioms finrank_le_two_mul_ker_of_square_zero

end Emergent.FoldedCube.Rev2
