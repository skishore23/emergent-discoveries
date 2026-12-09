import MatchingAverage
import RelabeledInversePentagonSpec

namespace RelabeledInverse

open ArbitraryAffine (Word)
open scoped BigOperators

/-- Summing a function of the two disjoint restricted words over all
    physical starts multiplies its two-word sum by the complementary fiber size. -/
theorem full_start_sum {m k : ℕ} (l r : Fin k ↪ Fin m)
    (hd : Disjoint (Set.range l) (Set.range r)) (f : Word 5 k → Word 5 k → ℚ) :
    ∃ c : ℕ, (c : ℚ) * 5 ^ (2 * k) = 5 ^ m ∧
      (∑ s : Word 5 m, f (s ∘ l) (s ∘ r)) =
        c * ∑ u : Word 5 k, ∑ v : Word 5 k, f u v := by
  classical
  let j : Fin k ⊕ Fin k → Fin m := Sum.elim l r
  have hj : Function.Injective j := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (l.injective h)
      | inr b => exact False.elim (Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩)
    | inr a =>
      cases y with
      | inl b => exact False.elim (Set.disjoint_left.mp hd ⟨b, rfl⟩ ⟨a, h⟩)
      | inr b => exact congrArg Sum.inr (r.injective h)
  let C := ((Set.range j)ᶜ : Set (Fin m))
  let e : ((Fin k ⊕ Fin k) ⊕ C) ≃ Fin m :=
    ((Equiv.ofInjective j hj).sumCongr (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range j))
  let W := C → ZMod 5
  let E : Word 5 m ≃ (Word 5 k × Word 5 k) × W :=
    ((Equiv.arrowCongr e.symm (Equiv.refl (ZMod 5))).trans
      (Equiv.sumArrowEquivProdArrow (Fin k ⊕ Fin k) C (ZMod 5))).trans
        ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin k) (ZMod 5)).prodCongr (Equiv.refl W))
  have hE (s : Word 5 m) : (E s).1 = (s ∘ l, s ∘ r) := by
    rfl
  let c := Fintype.card W
  refine ⟨c, ?_, ?_⟩
  · have hc := Fintype.card_congr E
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
    have hnat : c * 5 ^ (2 * k) = 5 ^ m := by
      rw [two_mul, pow_add, mul_comm c]
      exact hc.symm
    exact_mod_cast hnat
  · calc
      (∑ s : Word 5 m, f (s ∘ l) (s ∘ r)) =
          ∑ w : (Word 5 k × Word 5 k) × W, f w.1.1 w.1.2 :=
        Fintype.sum_equiv E _ _ (fun s => by rw [hE])
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.mul_sum, Fintype.sum_prod_type]

end RelabeledInverse
