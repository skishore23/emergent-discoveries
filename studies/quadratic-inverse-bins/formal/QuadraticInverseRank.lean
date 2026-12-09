import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

namespace QuadraticInverse

open Module LinearMap Submodule

variable {F V X : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [AddCommGroup X] [Module F X] [Module.Finite F V] [Module.Finite F X]

noncomputable abbrev linRank (A : V →ₗ[F] X) := finrank F A.range

noncomputable abbrev codim (S : Submodule F V) := finrank F (V ⧸ S)

omit [Module.Finite F X] in
theorem rank_add_le (A B : V →ₗ[F] X) : linRank (A + B) ≤ linRank A + linRank B := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (by
    change finrank F (A.range ⊔ B.range : Submodule F X) ≤ finrank F A.range + finrank F B.range
    omega)

omit [Module.Finite F X] in
theorem rank_sub_le (A B : V →ₗ[F] X) : linRank (A - B) ≤ linRank A + linRank B := by
  have h := rank_add_le A (-B)
  change finrank F (A + -B).range ≤ finrank F A.range + finrank F (-B).range at h
  rw [LinearMap.range_neg B] at h
  rw [sub_eq_add_neg]
  exact h

omit [Module.Finite F X] in
theorem rank_quotient_comp (A : V →ₗ[F] X) (Z : Submodule F X) :
    linRank (Z.mkQ.comp A) + finrank F (A.range ⊓ Z : Submodule F X) = linRank A := by
  let g := Z.mkQ.comp A.range.subtype
  have hr : g.range = (Z.mkQ.comp A).range := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  have hk : g.ker = (A.range ⊓ Z).comap A.range.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  have he := (Submodule.comapSubtypeEquivOfLe
    (show A.range ⊓ Z ≤ A.range from inf_le_left)).finrank_eq
  have hh := g.finrank_range_add_finrank_ker
  rw [hr, hk, he] at hh
  exact hh

theorem codim_map_subtype (D : Submodule F V) (S : Submodule F D) :
    codim (S.map D.subtype) = codim S + codim D := by
  have hh := D.finrank_quotient_add_finrank
  have hs := S.finrank_quotient_add_finrank
  have hm := (Submodule.equivMapOfInjective D.subtype D.subtype_injective S).finrank_eq
  have hg := (S.map D.subtype).finrank_quotient_add_finrank
  change finrank F (V ⧸ S.map D.subtype) = finrank F (D ⧸ S) + finrank F (V ⧸ D)
  omega

theorem finrank_comap_quotient (Y : Submodule F X) (S : Submodule F (X ⧸ Y)) :
    finrank F (S.comap Y.mkQ) = finrank F S + finrank F Y := by
  let T := S.comap Y.mkQ
  let g := Y.mkQ.comp T.subtype
  have hr : g.range = S := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq]
    simp [Submodule.range_mkQ]
  have hk : g.ker = Y.comap T.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have he := (Submodule.comapSubtypeEquivOfLe (Y.le_comap_mkQ S)).finrank_eq
  have hh := g.finrank_range_add_finrank_ker
  rw [hr, hk, he] at hh
  exact hh.symm

abbrev compress (A B : V →ₗ[F] X) : A.ker →ₗ[F] (X ⧸ A.range) :=
  A.range.mkQ.comp (B.comp A.ker.subtype)

omit [Module.Finite F X] in
/-- The compressed operator has at most half the maximum pencil rank.
The quotient by the image of a complement in the kernel charges the same
dimension to both B and A+B, while retaining all of the rank of A. -/
theorem compress_half (A B : V →ₗ[F] X)
    (hB : linRank B ≤ linRank A) (hAB : linRank (A+B) ≤ linRank A) :
    2 * linRank (compress A B) ≤ linRank A := by
  let C := compress A B
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl C.ker
  let G := (B.comp A.ker.subtype).comp S.subtype
  let Z := G.range
  have hG : Function.Injective (A.range.mkQ.comp G) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    have hz : x.val ∈ C.ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
    exact Submodule.disjoint_def.mp hS.disjoint x.val hz x.property
  have hzA : Disjoint A.range Z := by
    rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨x, rfl⟩ := hz'
    have hx : (A.range.mkQ.comp G) x = 0 := by simpa using hz
    have he : x = 0 := hG (by simpa using hx)
    simp [he]
  have hzB : Z ≤ B.range := fun _ ⟨x, hx⟩ => ⟨x.val.val, hx⟩
  have hzAB : Z ≤ (A+B).range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x.val.val, ?_⟩
    change A x.val.val + B x.val.val = B x.val.val
    rw [LinearMap.mem_ker.mp x.val.property, zero_add]
  have hd : finrank F Z = linRank C := by
    have hh := C.finrank_range_add_finrank_ker
    change linRank C + finrank F C.ker = finrank F A.ker at hh
    have hs := Submodule.finrank_add_eq_of_isCompl hS
    have hG' : Function.Injective G := fun x y he => hG (congrArg A.range.mkQ he)
    rw [show Z = G.range from rfl, LinearMap.finrank_range_of_inj hG']
    omega
  have h₁ := rank_quotient_comp B Z
  have h₂ := rank_quotient_comp (A+B) Z
  have h₃ := rank_quotient_comp A Z
  rw [inf_eq_right.mpr hzB, hd] at h₁
  rw [inf_eq_right.mpr hzAB, hd] at h₂
  rw [hzA.eq_bot, finrank_bot, add_zero] at h₃
  have hh := rank_sub_le (Z.mkQ.comp (A+B)) (Z.mkQ.comp B)
  have he : Z.mkQ.comp (A+B) - Z.mkQ.comp B = Z.mkQ.comp A := by
    rw [LinearMap.comp_add, add_sub_cancel_right]
  rw [he] at hh
  change 2 * linRank C ≤ _
  omega

end QuadraticInverse
