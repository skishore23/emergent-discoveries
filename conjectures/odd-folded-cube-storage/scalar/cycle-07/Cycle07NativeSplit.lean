import Cycle07FourChannel

open scoped BigOperators

namespace Emergent.FoldedCube.Rev2

private def prepend (k : ℕ) (a b : ZMod 2) (v : Vertex k) : Vertex (k + 1) :=
  Fin.cons a (Fin.cons b v)

private theorem prepend_add (k : ℕ) (a b c e : ZMod 2) (v w : Vertex k) :
    prepend k a b v + prepend k c e w = prepend k (a+c) (b+e) (v+w) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> rfl

private theorem step_first (k : ℕ) :
    step (k + 1) 0 = prepend k 1 0 0 := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;>
    simp [step, prepend, Fin.ext_iff]

private theorem step_second (k : ℕ) :
    step (k + 1) (Fin.succ (0 : Fin (2*k+1))) = prepend k 0 1 0 := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;>
    simp [step, prepend, Fin.ext_iff]

private theorem step_tail (k : ℕ) (i : Fin (2*k)) :
    step (k+1) i.succ.succ = prepend k 0 0 (step k i) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) j <;>
    simp [step, prepend, Fin.ext_iff]

private theorem antipode_split (k : ℕ) :
    antipode (k+1) = prepend k 1 1 (antipode k) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> rfl

private theorem prepend_decompose (k : ℕ) (v : Vertex (k + 1)) :
    prepend k (v 0) (v (Fin.succ 0)) (fun i => v i.succ.succ) = v := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> rfl

abbrev Word (k : ℕ) (K : Type*) := Vertex k → K

private def splitFun (k : ℕ) (K : Type*) (u : Word (k+1) K) :
    Word k K × Word k K × Word k K × Word k K :=
  (fun v => u (prepend k 0 0 v), fun v => u (prepend k 1 0 v),
   fun v => u (prepend k 0 1 v), fun v => u (prepend k 1 1 v))

private def unsplitFun (k : ℕ) (K : Type*) (u : Word k K × Word k K × Word k K × Word k K)
    (v : Vertex (k+1)) : K :=
  let w : Vertex k := fun i => v i.succ.succ
  if v (Fin.succ 0) = 0 then
    if v 0 = 0 then u.1 w else u.2.1 w
  else
    if v 0 = 0 then u.2.2.1 w else u.2.2.2 w

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private def splitWords (k : ℕ) (K : Type*) [Field K] :
    Word (k+1) K ≃ₗ[K] (Word k K × Word k K × Word k K × Word k K) where
  toFun := splitFun k K
  invFun := unsplitFun k K
  left_inv u := by
    funext v
    have he := prepend_decompose k v
    rw [← he]
    rcases bit_cases (v 0) with h | h <;>
      rcases bit_cases (v (Fin.succ 0)) with j | j <;>
      rw [h, j] <;> rfl
  right_inv x := by
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def innerD (k : ℕ) (K : Type*) [Field K] :
    Module.End K (Word k K) :=
  1 + ∑ i, weightedShift k K 1 (step k i)

private def innerG (k : ℕ) (K : Type*) [Field K] :
    Module.End K (Word k K) :=
  weightedShift k K 1 (antipode k)

private theorem innerD_apply (k : ℕ) (K : Type*) [Field K] (u : Word k K) (v : Vertex k) :
    innerD k K u v = u v + ∑ i, u (v + step k i) := by
  simp [innerD, Finset.sum_apply]

private theorem innerG_apply (k : ℕ) (K : Type*) [Field K] (u : Word k K) (v : Vertex k) :
    innerG k K u v = u (v + antipode k) := by
  simp [innerG]

private theorem uniform_eval_split (k : ℕ) (K : Type*) [Field K]
    (u : Word (k+1) K) (a b : ZMod 2) (v : Vertex k) :
    fitting (k+1) K (fun _ => 1) 1 u (prepend k a b v) =
      innerD k K (fun w => u (prepend k a b w)) v +
      u (prepend k (a+1) b v) + u (prepend k a (b+1) v) +
      u (prepend k (a+1) (b+1) (v + antipode k)) := by
  rw [fitting_apply_native, innerD_apply]
  simp only [one_mul]
  have hs (f : Fin (2*k+2) → K) :
      (∑ i, f i) = f 0 + (f (Fin.succ 0) + ∑ i : Fin (2*k), f i.succ.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  let f : Fin (2*k+2) → K := fun x => u (prepend k a b v + step (k + 1) x)
  change u (prepend k a b v) + (∑ x : Fin (2*k+2), f x) +
    u (prepend k a b v + antipode (k+1)) = _
  rw [hs f]
  dsimp only [f]
  simp only [step_first, step_second, step_tail,
    antipode_split, prepend_add, add_zero]
  abel

private theorem split_intertwines (k : ℕ) (K : Type*) [Field K]
    (u : Word (k+1) K) :
    splitWords k K (fitting (k+1) K (fun _ => 1) 1 u) =
      uniformChannelMap (innerD k K) (innerG k K) (splitWords k K u) := by
  have h₁ : (1 : ZMod 2) + 1 = 0 := by decide
  have h₀ : (0 : ZMod 2) + 1 = 1 := by decide
  change splitFun k K _ = uniformChannelMap _ _ (splitFun k K u)
  simp only [splitFun, uniformChannelMap, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext v <;>
    rw [uniform_eval_split] <;>
    simp only [h₁, h₀, Pi.add_apply, innerG_apply] <;> abel

#print axioms split_intertwines


private theorem inner_sum (k : ℕ) (K : Type*) [Field K] :
    innerD k K + innerG k K = fitting k K (fun _ => 1) 1 := by
  rw [fitting_as_shifts]
  rfl

private theorem inner_involutions (k : ℕ) (K : Type*) [Field K] [CharP K 2] :
    let d := innerD k K
    let g := innerG k K
    (∀ v, d (d v) = v) ∧ (∀ v, g (g v) = v) ∧ (∀ v, g (d v) = d (g v)) := by
  let d := innerD k K
  let g := innerG k K
  have hgd : Commute g d := by
    change Commute g (1 + ∑ i, weightedShift k K 1 (step k i))
    exact (Commute.one_right g).add_right
      (Commute.sum_right _ _ g (fun _ _ => weightedShift_commute k K 1 1 _ _))
  have hg : g * g = 1 := by
    change weightedShift k K 1 _ * weightedShift k K 1 _ = _
    rw [weightedShift_square, one_mul, one_smul]
  have cancel (A : Module.End K (Word k K)) : A + A = 0 := by
    apply LinearMap.ext
    intro u
    funext v
    exact CharTwo.add_self_eq_zero _
  have hh : (d + g) * (d + g) = 0 := by
    change (innerD k K + innerG k K) * (innerD k K + innerG k K) = 0
    rw [inner_sum, fitting_square]
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, CharTwo.two_eq_zero,
      CharTwo.add_self_eq_zero]
  have hd0 : d * d + 1 = 0 := by
    calc
      d * d + 1 = d * d + g * g + (g * d + g * d) := by
        rw [hg, cancel, add_zero]
      _ = (d + g) * (d + g) := by
        rw [add_mul, mul_add, mul_add, hgd.symm.eq]
        abel
      _ = 0 := hh
  have hd : d * d = 1 := by
    calc
      d * d = (d * d + 1) + 1 := by rw [add_assoc, cancel, add_zero]
      _ = 1 := by rw [hd0, zero_add]
  exact ⟨fun v => DFunLike.congr_fun hd v, fun v => DFunLike.congr_fun hg v,
    fun v => DFunLike.congr_fun hgd.eq v⟩

theorem uniform_dimension_recurrence (k : ℕ) (K : Type*) [Field K] [CharP K 2] :
    Module.finrank K (storageSpace (k+1) K (fun _ => 1) 1) =
      2 ^ (2*k) + 2 * Module.finrank K (storageSpace k K (fun _ => 1) 1) := by
  let S := splitWords k K
  let p := storageSpace (k+1) K (fun _ => 1) 1
  let q := (uniformChannelMap (innerD k K) (innerG k K)).ker
  have hmap : p.map S.toLinearMap = q := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hm : fitting (k+1) K (fun _ => 1) 1 u = 0 := LinearMap.mem_ker.mp hu
      apply LinearMap.mem_ker.mpr
      change uniformChannelMap (innerD k K) (innerG k K) (S u) = 0
      rw [show uniformChannelMap (innerD k K) (innerG k K) (S u) =
          S (fitting (k+1) K (fun _ => 1) 1 u) from (split_intertwines k K u).symm,
        hm, map_zero]
    · intro hx
      refine ⟨S.symm x, LinearMap.mem_ker.mpr ?_, S.apply_symm_apply x⟩
      apply S.injective
      rw [map_zero]
      have he : S (fitting (k+1) K (fun _ => 1) 1 (S.symm x)) =
          uniformChannelMap (innerD k K) (innerG k K) (S (S.symm x)) :=
        split_intertwines k K (S.symm x)
      rw [he, S.apply_symm_apply, LinearMap.mem_ker.mp hx]
  obtain ⟨hd,hg,hcomm⟩ := inner_involutions k K
  have h1 := (S.ofSubmodules p q hmap).finrank_eq
  have h2 := (uniformChannelKernelEquiv (innerD k K) (innerG k K) hd hg hcomm).finrank_eq
  change Module.finrank K (Word k K × (innerD k K + innerG k K).ker ×
    (innerD k K + innerG k K).ker) = Module.finrank K q at h2
  have hcard : Module.finrank K (Word k K) = 2 ^ (2*k) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Vertex]
  rw [Module.finrank_prod, Module.finrank_prod, inner_sum, hcard] at h2
  have h3 : 2^(2*k) + (Module.finrank K (storageSpace k K (fun _ => 1) 1) +
      Module.finrank K (storageSpace k K (fun _ => 1) 1)) = Module.finrank K q := h2
  exact h1.trans (h3.symm.trans (congrArg (fun n : ℕ => 2^(2*k) + n) (two_mul _).symm))

private theorem uniform_zero (K : Type*) [Field K] [CharP K 2] :
    Module.finrank K (storageSpace 0 K (fun _ => 1) 1) = 1 := by
  have f0 : fitting 0 K (fun _ => 1) 1 = 0 := by
    apply LinearMap.ext
    intro u
    funext v
    rw [fitting_apply_native]
    have hv : v + antipode 0 = v := by
      funext i
      exact Fin.elim0 i
    simp [hv, CharTwo.add_self_eq_zero]
  rw [storageSpace, f0, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card]
  simp [Vertex]

theorem uniform_dimension_doubled (k : ℕ) (K : Type*) [Field K] [CharP K 2] :
    2 * Module.finrank K (storageSpace k K (fun _ => 1) 1) = 2 ^ (2*k) + 2 ^ k := by
  induction k with
  | zero => simp [uniform_zero]
  | succ k ih =>
    rw [uniform_dimension_recurrence]
    have hpow : (2 : ℕ) ^ (2*(k+1)) = 4 * 2^(2*k) := by
      rw [show 2*(k+1) = 2*k+2 by omega, pow_add]
      omega
    rw [hpow, pow_succ]
    omega

theorem scalarDimension_proved : ScalarDimension := by
  apply scalarDimension_iff_uniform.mpr
  intro k hk K _ _
  have hd := uniform_dimension_doubled k K
  have hp₁ : (2 : ℕ) ^ (2*k) = 2 * 2^(2*k-1) := by
    conv_lhs => rw [show 2*k = (2*k-1)+1 by omega, pow_succ]
    omega
  have hp₂ : (2 : ℕ) ^ k = 2 * 2^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    omega
  rw [hp₁, hp₂] at hd
  omega

#print axioms uniform_dimension_recurrence
#print axioms scalarDimension_proved

end Emergent.FoldedCube.Rev2
