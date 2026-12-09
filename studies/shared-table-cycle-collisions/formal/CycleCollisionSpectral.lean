import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

open Matrix Unitary
open scoped BigOperators

namespace CycleCollision

/-- The squared matrix mass is bounded by the top Gram eigenvalue times the block area. -/
theorem gram_mass_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty α] (A : Matrix α β ℝ) (l : ℕ) :
    (∑ i, ∑ j, A i j) ^ (2 * l) ≤
      ((Fintype.card α : ℝ) * Fintype.card β) ^ l * trace ((A * Aᵀ) ^ l) := by
  classical
  let G := A * Aᵀ
  have hG : G.PosSemidef := by simpa [G] using posSemidef_self_mul_conjTranspose A
  let e := hG.isHermitian.eigenvalues
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  have hn (i : α) : 0 ≤ e i := hG.eigenvalues_nonneg i
  let U := hG.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℝ (Matrix α α ℝ) U
  have hdiag : G = F (diagonal e) := by
    simpa [F, U, e, Function.comp_def] using hG.isHermitian.spectral_theorem
  have htop : (e u • (1 : Matrix α α ℝ) - G).PosSemidef := by
    have he : e u • (1 : Matrix α α ℝ) - diagonal e = diagonal (fun i => e u - e i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
    rw [hdiag, show e u • (1 : Matrix α α ℝ) = F (e u • 1) by simp [map_smul], ← map_sub, he]
    change ((↑U : Matrix α α ℝ) * diagonal (fun i => e u - e i) * star (↑U : Matrix α α ℝ)).PosSemidef
    rw [Matrix.star_eq_conjTranspose]
    exact (posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hu i (Finset.mem_univ i)))).mul_mul_conjTranspose_same _
  have hquad := htop.dotProduct_mulVec_nonneg (1 : α → ℝ)
  have hdot : (1 : α → ℝ) ⬝ᵥ (G *ᵥ (1 : α → ℝ)) ≤ e u * Fintype.card α := by
    simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct, mul_comm,
      Finset.sum_sub_distrib, ← Finset.mul_sum] using hquad
  let col : β → ℝ := fun j => ∑ i, A i j
  have hcol : (1 : α → ℝ) ⬝ᵥ (G *ᵥ (1 : α → ℝ)) = ∑ j, col j ^ 2 := by
    change (1 : α → ℝ) ⬝ᵥ ((A * Aᵀ) *ᵥ 1) = _
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec A]
    simp [col, Matrix.mulVec, dotProduct, pow_two]
  have hs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β)) (f := col)
  rw [Finset.card_univ, ← hcol, show (∑ j, col j) = ∑ i, ∑ j, A i j from Finset.sum_comm] at hs
  have hm := hs.trans (mul_le_mul_of_nonneg_left hdot (by positivity : 0 ≤ (Fintype.card β : ℝ)))
  rw [show (Fintype.card β : ℝ) * (e u * Fintype.card α) =
    ((Fintype.card α : ℝ) * Fintype.card β) * e u by ring] at hm
  have hp := pow_le_pow_left₀ (sq_nonneg _) hm l
  rw [← pow_mul, mul_pow] at hp
  have ht : e u ^ l ≤ trace (G ^ l) := by
    have he : trace (G ^ l) = ∑ i, e i ^ l := by
      rw [hdiag, ← map_pow]
      change trace ((↑U : Matrix α α ℝ) * (diagonal e ^ l) * (↑(star U) : Matrix α α ℝ)) = _
      rw [trace_mul_cycle, coe_star, coe_star_mul_self, one_mul]
      simp [diagonal_pow]
    rw [he]
    exact Finset.single_le_sum (fun i _ => pow_nonneg (hn i) _) (Finset.mem_univ u)
  exact hp.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end CycleCollision
