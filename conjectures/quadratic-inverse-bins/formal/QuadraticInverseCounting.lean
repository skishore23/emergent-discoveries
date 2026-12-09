import QuadraticInverseRank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace QuadraticInverse

open Module LinearMap

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {U V X : Type*} [AddCommGroup U] [Module (ZMod p) U]
variable [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup X] [Module (ZMod p) X]

theorem card_module (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    [Fintype M] : Fintype.card M = p^finrank (ZMod p) M := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

noncomputable def kernelSet [Fintype U] (f : U →ₗ[ZMod p] X) : Finset U := by
  classical
  exact Finset.univ.filter (fun u => f u = 0)

@[simp] theorem mem_kernelSet [Fintype U] (f : U →ₗ[ZMod p] X) (u : U) :
    u ∈ kernelSet f ↔ f u = 0 := by
  classical
  simp [kernelSet]

theorem card_kernelSet [Fintype U] (f : U →ₗ[ZMod p] X) :
    (kernelSet f).card = p^finrank (ZMod p) f.ker := by
  classical
  let E : ↥(kernelSet f) ≃ f.ker :=
    { toFun := fun x => ⟨x.val, LinearMap.mem_ker.mpr ((mem_kernelSet f _).mp x.property)⟩
      invFun := fun x => ⟨x.val, (mem_kernelSet f _).mpr (LinearMap.mem_ker.mp x.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr E, card_module (p := p)]

theorem kernel_mul_rank [Fintype U] (f : U →ₗ[ZMod p] X) :
    (kernelSet f).card * p^linRank f = Fintype.card U := by
  rw [card_kernelSet, ← pow_add, add_comm, card_module (p := p) U]
  rw [LinearMap.finrank_range_add_finrank_ker]

noncomputable def zeroPairs [Fintype U] [Fintype V] (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) :
    Finset (U × V) := by
  classical
  exact Finset.univ.filter (fun uv => P uv.1 uv.2 = 0)

@[simp] theorem mem_zeroPairs [Fintype U] [Fintype V]
    (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) (x : U × V) :
    x ∈ zeroPairs P ↔ P x.1 x.2 = 0 := by
  classical
  simp [zeroPairs]

theorem card_zeroPairs_right [Fintype U] [Fintype V] (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) :
    (zeroPairs P).card = ∑ v : V, (kernelSet (P.flip v)).card := by
  classical
  have h (v : V) : (kernelSet (P.flip v)).card = ∑ u : U, if P u v = 0 then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  have he := Fintype.sum_prod_type (fun x : U × V => if P x.1 x.2 = 0 then (1 : ℕ) else 0)
  rw [← he, Finset.sum_boole]
  rfl

theorem weighted_kernel_sum [Fintype U] [Fintype V] (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) :
    (∑ v : V, ∑ u ∈ kernelSet (P.flip v), p^linRank (P u)) =
      Fintype.card V * Fintype.card U := by
  classical
  have he (v : V) : (∑ u ∈ kernelSet (P.flip v), p^linRank (P u)) =
      ∑ u : U, if P u v = 0 then p^linRank (P u) else 0 := by
    rw [← Finset.sum_filter]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  have h (u : U) : (∑ v : V, if P u v = 0 then p^linRank (P u) else 0) =
      Fintype.card V := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact kernel_mul_rank (P u)
  simp [h, Nat.mul_comm]

end QuadraticInverse
