import QuadraticInverseRank

namespace QuadraticInverse

open Module LinearMap Submodule

universe u v

variable {F : Type*} [Field F] {U : Type v} [AddCommGroup U] [Module F U] [Fintype U]

private def compressedPencil {V X : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup X] [Module F X] (P : U →ₗ[F] V →ₗ[F] X) (A : V →ₗ[F] X) :
    U →ₗ[F] A.ker →ₗ[F] (X ⧸ A.range) where
  toFun u := compress A (P u)
  map_add' u w := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' c u := by
    apply LinearMap.ext
    intro x
    simp

/-- Iterated half-rank compression of a bounded-rank pencil.
The cost counts input codimension and discarded output dimension. -/
theorem pencil_compress (t : ℕ) :
    ∀ {V X : Type u} [AddCommGroup V] [Module F V] [AddCommGroup X] [Module F X]
      [Module.Finite F V] [Module.Finite F X] (P : U →ₗ[F] V →ₗ[F] X),
      (∀ a, linRank (P a) ≤ t) →
      ∃ (D : Submodule F V) (Y : Submodule F X),
        codim D + finrank F Y ≤ 4*t ∧ ∀ a x, x ∈ D → P a x ∈ Y := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro V X _ _ _ _ _ _ P hP
    by_cases ht : t = 0
    · subst t
      have hzero : codim (⊤ : Submodule F V) = 0 := by
        have hh := (⊤ : Submodule F V).finrank_quotient_add_finrank
        rw [finrank_top] at hh
        change finrank F (V ⧸ (⊤ : Submodule F V)) = 0
        omega
      refine ⟨⊤, ⊥, by simp only [hzero, finrank_bot, add_zero, mul_zero, le_refl], fun a x _ => ?_⟩
      have hz : (P a).range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hP a))
      exact hz ▸ LinearMap.mem_range_self _ _
    obtain ⟨a, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset U)
      (fun u => linRank (P u)) Finset.univ_nonempty
    let A := P a
    let C := compressedPencil P A
    have hC (x : U) : linRank (C x) ≤ t/2 := by
      have hb := hmax x (Finset.mem_univ _)
      have hab : linRank (A + P x) ≤ linRank A := by
        rw [← map_add]
        exact hmax (a+x) (Finset.mem_univ _)
      have hh := (compress_half A (P x) hb hab).trans (hP a)
      change linRank (compress A (P x)) ≤ t/2
      omega
    obtain ⟨D, Y, hDY, hmem⟩ := ih (t/2) (by omega) C hC
    refine ⟨D.map A.ker.subtype, Y.comap A.range.mkQ, ?_, ?_⟩
    · rw [codim_map_subtype, finrank_comap_quotient]
      have hh := A.finrank_range_add_finrank_ker
      have hq := A.ker.finrank_quotient_add_finrank
      change linRank A + finrank F A.ker = finrank F V at hh
      change codim A.ker + finrank F A.ker = finrank F V at hq
      have he : codim A.ker = linRank A := by omega
      rw [he]
      have ha : linRank A ≤ t := hP a
      change codim D + linRank A + (finrank F Y + linRank A) ≤ 4*t
      omega
    · intro u x hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hmem u y hy

end QuadraticInverse
