import PrimeAffineLift
import PrimeAffineRank

open scoped BigOperators

namespace PrimeAffine

private theorem remainderBound {p q n m r : ℕ} [Fact (Nat.Prime p)]
    (hq : 2 ≤ q) (hpq : 2 * q < p)
    (A : Word p m →ₗ[ZMod p] Word p r) (Λ : Word p m →ₗ[ZMod p] Word p n)
    (hcommon : ∀ w, A w = 0 → Λ w = 0 → w = 0)
    (hguard : ∀ w, A w = 0 → AtMostOneThreshold q w → ∀ i, cyclicDistance (Λ w i) < q)
    (round : Rounds (fun i => A (unitWord i)) Finset.univ q) :
    round.rest.card ≤ 2 * p * r * q := by
  classical
  let R := round.rest
  let T := round.block
  let row (i : Fin n) : Word p m →ₗ[ZMod p] ZMod p := (LinearMap.proj i).comp Λ
  have hann (i : Fin n) : ∃ j, ∀ z, Relation A (T j) R z → row i (castWord z) = 0 :=
    row_annihilates_family hq hpq A (row i) (fun w hw ht => hguard w hw ht i)
      T R round.disjoint_block round.disjoint_rest
  choose color hcolor using hann
  let Rows (j : Fin q) := {i : Fin n // color i = j}
  let B (j : Fin q) : Word p m →ₗ[ZMod p] (Rows j → ZMod p) :=
    LinearMap.pi (fun i => row i.val)
  let P (j : Fin q) := A.prod (B j)
  let cols (j : Fin q) (i : ↑R) := P j (unitWord i.val)
  let S (j : Fin q) := Submodule.span (ZMod p) (Set.range (cols j))
  have hrank (j : Fin q) : Module.finrank (ZMod p) (S j) ≤ 2 * p * r := by
    have hB (z) (hz : Relation A (T j) R z) : B j (castWord z) = 0 := by
      ext i
      change row i.val (castWord z) = 0
      exact hcolor i.val z (i.property.symm ▸ hz)
    obtain ⟨F, hF, hcard, hhalf⟩ := liftSubsetSums A (B j) (T j) R (round.disjoint_rest j) hB
    have hsize : F.card ≤ p ^ r := by
      rw [hcard, ← word_card]
      exact Finset.card_le_univ _
    obtain ⟨v, hv, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq
      (ZMod p) (Set.range (cols j))
    have hO (i : Fin (Module.finrank (ZMod p) (S j))) :
        F.card ≤ 2 * (F ∩ translate F (v i)).card := by
      obtain ⟨k, hk⟩ := hv i
      rw [← hk]
      exact hhalf k.val k.property (round.overlap j k.val k.property)
    have hb := independent_half_overlap (r := r) (show 4 ≤ p by omega) v hind F hF hsize hO
    simpa using hb
  let qword (f : ↑R → ZMod p) : Word p m := ∑ i : ↑R, f i • unitWord i.val
  let stack : (↑R → ZMod p) →ₗ[ZMod p] ((j : Fin q) → S j) :=
    LinearMap.pi (fun j => ∑ i : ↑R,
      (LinearMap.proj i).smulRight ⟨cols j i, Submodule.subset_span ⟨i, rfl⟩⟩)
  have hstack (f : ↑R → ZMod p) (j : Fin q) :
      (stack f j).val = P j (qword f) := by
    simp [stack, qword, cols, map_sum]
  have hzero (f : ↑R → ZMod p) (hf : stack f = 0) : f = 0 := by
    have hz (j : Fin q) : P j (qword f) = 0 := by
      rw [← hstack, hf]
      rfl
    have hA : A (qword f) = 0 := congrArg Prod.fst (hz ⟨0, by omega⟩)
    have hΛ : Λ (qword f) = 0 := by
      ext i
      exact congrFun (congrArg Prod.snd (hz (color i))) ⟨i, rfl⟩
    have hw := hcommon (qword f) hA hΛ
    ext i
    have he : qword f i.val = f i := by
      change (LinearMap.proj i.val : Word p m →ₗ[ZMod p] ZMod p)
        (∑ k : ↑R, f k • unitWord k.val) = f i
      rw [map_sum]
      change (∑ k : ↑R, f k * unitWord k.val i.val) = f i
      rw [Finset.sum_eq_single i]
      · simp [unitWord]
      · intro k _ hk
        have hv : i.val ≠ k.val := fun he => hk (Subtype.ext he.symm)
        rw [show unitWord (p := p) k.val i.val = 0 from Pi.single_eq_of_ne hv 1, mul_zero]
      · simp
    simpa [hw] using he.symm
  have hinj : Function.Injective stack := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    exact hzero
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at hdim
  have hcard : R.card ≤ ∑ j : Fin q, Module.finrank (ZMod p) (S j) := by
    simpa using hdim
  apply hcard.trans
  calc
    (∑ j : Fin q, Module.finrank (ZMod p) (S j)) ≤ ∑ _ : Fin q, (2 * p * r) :=
      Finset.sum_le_sum (fun j _ => hrank j)
    _ = 2 * p * r * q := by simp [Nat.mul_comm]

/-- The one-threshold matrix bound for the pinned specification. -/
theorem matrix_bound : matrixStatement := by
  intro p q n m r inst hq hpq A Λ hcommon hguard
  obtain ⟨round⟩ := rounds_exists (fun i => A (unitWord i)) Finset.univ q
  have hr := remainderBound hq hpq A Λ hcommon hguard round
  have hc := round.cost
  rw [Finset.card_univ, Fintype.card_fin] at hc
  calc
    m ≤ 2 * p * r * q + round.rest.card := hc
    _ ≤ 2 * p * r * q + 2 * p * r * q := Nat.add_le_add_left hr _
    _ = (4 * p * q) * r := by ring

end PrimeAffine
