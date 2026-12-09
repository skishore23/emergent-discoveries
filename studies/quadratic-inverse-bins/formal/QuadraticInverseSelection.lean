import QuadraticInverseCounting
import QuadraticInversePencil
import QuadraticInverseSpec

open scoped BigOperators

namespace QuadraticInverse

open Module LinearMap

variable {p : ℕ} [Fact (Nat.Prime p)]
universe u

variable {U : Type*} {V X : Type u} [AddCommGroup U] [Module (ZMod p) U] [Fintype U]
variable [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
variable [AddCommGroup X] [Module (ZMod p) X]

/-- Select a kernel with small codimension and bounded mean rank weight. -/
theorem select_kernel (hp : 2 < p) (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) (e : ℕ)
    (hzero : Fintype.card U * Fintype.card V ≤ p^e * (zeroPairs P).card) :
    ∃ v : V, linRank (P.flip v) ≤ e+1 ∧
      (∑ u ∈ kernelSet (P.flip v), p^linRank (P u)) ≤
        p^(e+1) * (kernelSet (P.flip v)).card := by
  classical
  by_contra! h
  let w (v : V) := (kernelSet (P.flip v)).card
  let s (v : V) := ∑ u ∈ kernelSet (P.flip v), p^linRank (P u)
  have hlocal (v : V) : p^(e+1) * w v ≤ Fintype.card U + s v := by
    by_cases hv : linRank (P.flip v) ≤ e+1
    · exact (h v hv).le.trans (Nat.le_add_left _ _)
    · have hle := Nat.pow_le_pow_right (show 0 < p from NeZero.pos p)
        (Nat.le_of_lt (Nat.lt_of_not_ge hv))
      calc
        _ ≤ p^linRank (P.flip v) * w v := Nat.mul_le_mul_right _ hle
        _ = Fintype.card U := by
          rw [Nat.mul_comm]
          exact kernel_mul_rank (P.flip v)
        _ ≤ _ := Nat.le_add_right _ _
  have hh := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hlocal v)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hh
  have hw : (∑ v : V, w v) = (zeroPairs P).card := (card_zeroPairs_right P).symm
  have hs : (∑ v : V, s v) = Fintype.card V * Fintype.card U := weighted_kernel_sum P
  rw [hw, hs] at hh
  change p^(e+1) * (zeroPairs P).card ≤ Fintype.card V * Fintype.card U +
    Fintype.card V * Fintype.card U at hh
  have hpairs : p * (Fintype.card U * Fintype.card V) ≤ p^(e+1) * (zeroPairs P).card := by
    calc
      _ ≤ p * (p^e * (zeroPairs P).card) := Nat.mul_le_mul_left _ hzero
      _ = _ := by rw [pow_succ]; ring
  have hpos : 0 < Fintype.card U * Fintype.card V := by positivity
  have hbig := Nat.mul_lt_mul_of_pos_right hp hpos
  apply hbig.not_ge
  exact hpairs.trans (hh.trans_eq (by ring))

/-- Differences of the low-rank directions cover the selected kernel. -/
theorem select_bounded_rank_subspace (hp : 2 < p) (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) (e : ℕ)
    (hzero : Fintype.card U * Fintype.card V ≤ p^e * (zeroPairs P).card) :
    ∃ D : Submodule (ZMod p) U, codim D ≤ e+1 ∧
      ∀ x ∈ D, linRank (P x) ≤ 2*(e+1) := by
  classical
  obtain ⟨v, hv, hs⟩ := select_kernel hp P e hzero
  let D := (P.flip v).ker
  let T := kernelSet (P.flip v)
  let G := T.filter (fun u => linRank (P u) ≤ e+1)
  let B := T.filter (fun u => ¬linRank (P u) ≤ e+1)
  have hpart : G.card + B.card = T.card := Finset.card_filter_add_card_filter_not (s := T) (fun u => linRank (P u) ≤ e+1)
  have hB : p * B.card ≤ T.card := by
    have hh : p^(e+2) * B.card ≤ p^(e+1) * T.card := by
      calc
        _ = ∑ _ ∈ B, p^(e+2) := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ B, p^linRank (P u) := by
          apply Finset.sum_le_sum
          intro u hu
          have hh := (Finset.mem_filter.mp hu).2
          exact Nat.pow_le_pow_right (NeZero.pos p) (show e+2 ≤ linRank (P u) by omega)
        _ ≤ ∑ u ∈ T, p^linRank (P u) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ _ := hs
    rw [show e+2 = (e+1)+1 by omega, pow_succ, Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (NeZero.pos p))
  have hT : 0 < T.card := Finset.card_pos.mpr ⟨0, (mem_kernelSet _ _).mpr (map_zero _)⟩
  have hhalf : T.card < 2 * G.card := by
    have hh := (Nat.mul_le_mul_right B.card (show 3 ≤ p by omega)).trans hB
    omega
  refine ⟨D, ?_, ?_⟩
  · have hq := D.finrank_quotient_add_finrank
    have hn := (P.flip v).finrank_range_add_finrank_ker
    change linRank (P.flip v) + finrank (ZMod p) D = finrank (ZMod p) U at hn
    change codim D + finrank (ZMod p) D = finrank (ZMod p) U at hq
    omega
  · intro x hx
    let shift (y : U) := y+x
    let G' := G.image shift
    have hG' : G'.card = G.card := Finset.card_image_of_injective _
      (fun a b hh => add_right_cancel hh)
    have hx₀ : (P.flip v) x = 0 := LinearMap.mem_ker.mp hx
    have hsub : G ∪ G' ⊆ T := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact (Finset.mem_filter.mp hy).1
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz₀ : (P.flip v) z = 0 := (mem_kernelSet _ _).mp (Finset.mem_filter.mp hz).1
        apply (mem_kernelSet _ _).mpr
        change (P.flip v) (z+x) = 0
        rw [map_add, hx₀, hz₀, add_zero]
    have hu := Finset.card_union_add_card_inter G G'
    have hl := Finset.card_le_card hsub
    obtain ⟨a, ha⟩ : (G ∩ G').Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨haG, haG'⟩ := Finset.mem_inter.mp ha
    obtain ⟨b, hbG, hab⟩ := Finset.mem_image.mp haG'
    have heq : x = a-b := by
      change b+x = a at hab
      rw [← hab]
      abel
    rw [heq, map_sub]
    exact (rank_sub_le (P a) (P b)).trans (by
      have ha := (Finset.mem_filter.mp haG).2
      have hb := (Finset.mem_filter.mp hbG).2
      omega)

theorem bilinear_compress (hp : 2 < p) [Module.Finite (ZMod p) X]
    (P : U →ₗ[ZMod p] V →ₗ[ZMod p] X) (e : ℕ)
    (hzero : Fintype.card U * Fintype.card V ≤ p^e * (zeroPairs P).card) :
    ∃ (D : Submodule (ZMod p) U) (E : Submodule (ZMod p) V) (W : Submodule (ZMod p) X),
      codim D + codim E + finrank (ZMod p) W ≤ 9*(e+1) ∧
      ∀ u ∈ D, ∀ v ∈ E, P u v ∈ W := by
  classical
  obtain ⟨D, hD, hP⟩ := select_bounded_rank_subspace hp P e hzero
  let _ : Fintype D := Fintype.ofFinite D
  obtain ⟨E, W, hEW, hw⟩ := pencil_compress (2*(e+1)) (P.comp D.subtype)
    (fun x => hP x.val x.property)
  refine ⟨D, E, W, by omega, fun u hu v hv => ?_⟩
  exact hw ⟨u, hu⟩ v hv

abbrev polar {Y X : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
    [AddCommGroup X] [Module (ZMod p) X] (Q : Y →ₗ[ZMod p] Y →ₗ[ZMod p] X) :=
  Q + Q.flip

theorem word_polar_compress (hp : 2 < p) {n m : ℕ}
    (Q : ArbitraryAffine.Word p m →ₗ[ZMod p] ArbitraryAffine.Word p m →ₗ[ZMod p]
      ArbitraryAffine.Word p n) (e : ℕ)
    (hzero : p^(2*m) ≤ p^e * (zeroPairs (polar Q)).card) :
    ∃ (D E : Submodule (ZMod p) (ArbitraryAffine.Word p m))
      (W : Submodule (ZMod p) (ArbitraryAffine.Word p n)),
      codim D + codim E + finrank (ZMod p) W ≤ 9*(e+1) ∧
      ∀ u ∈ D, ∀ v ∈ E, polar Q u v ∈ W := by
  apply bilinear_compress hp (polar Q) e
  simpa [ArbitraryAffine.Word, ZMod.card, two_mul, pow_add] using hzero

end QuadraticInverse
