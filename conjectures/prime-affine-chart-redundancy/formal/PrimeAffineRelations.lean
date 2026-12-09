import PrimeAffineSigned

open scoped BigOperators Pointwise

namespace PrimeAffine

variable {p q m r n : ℕ} [Fact (Nat.Prime p)]

def castWord (z : Fin m → ℤ) : Word p m := fun i => z i

def Relation (A : Word p m →ₗ[ZMod p] Word p r) (T R : Finset (Fin m))
    (z : Fin m → ℤ) : Prop :=
  A (castWord z) = 0 ∧ (∀ i, (z i).natAbs ≤ 1) ∧
    ∃ e : Option ↑R, ∀ i, i ∉ T → (∀ j ∈ e.toList, i ≠ j.val) → z i = 0

private theorem distance_intCast_le (z : ℤ) (hz : z.natAbs < p) :
    cyclicDistance (z : ZMod p) ≤ z.natAbs := by
  cases z with
  | ofNat k =>
    change k < p at hz
    change cyclicDistance ((k : ℤ) : ZMod p) ≤ k
    rw [Int.cast_natCast]

    change min ((k : ZMod p).val) (p - (k : ZMod p).val) ≤ k
    rw [ZMod.val_natCast_of_lt hz]
    exact min_le_left _ _
  | negSucc k =>
    change k + 1 < p at hz
    have hv := ZMod.val_natCast_of_lt (n := p) hz
    have hn : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at hv
      omega
    let _ : NeZero ((k + 1 : ℕ) : ZMod p) := ⟨hn⟩
    change min ((Int.negSucc k : ZMod p).val) (p - (Int.negSucc k : ZMod p).val) ≤ k + 1
    rw [Int.cast_negSucc, ZMod.val_neg_of_ne_zero, hv]
    omega

private theorem natAbs_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem signedInt {x : ZMod p} (hx : x ∈ signs 1) :
    ∃ k : ℤ, k.natAbs ≤ 1 ∧ (k : ZMod p) = x := by
  simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

theorem row_annihilates_family (hq : 2 ≤ q) (hpq : 2 * q < p)
    (A : Word p m →ₗ[ZMod p] Word p r) (row : Word p m →ₗ[ZMod p] ZMod p)
    (h : ∀ w, A w = 0 → AtMostOneThreshold q w → cyclicDistance (row w) < q)
    (T : Fin q → Finset (Fin m)) (R : Finset (Fin m))
    (hT : ∀ j k, j ≠ k → Disjoint (T j) (T k)) (hR : ∀ j, Disjoint (T j) R) :
    ∃ j, ∀ z, Relation A (T j) R z → row (castWord z) = 0 := by
  classical
  by_contra! hn
  choose z hz hnz using hn
  let a (j : Fin q) := row (castWord (z j))
  let F := ∑ j : Fin q, signs (a j)
  have hF : 2 * q + 1 ≤ F.card := by
    simpa [F, min_eq_right (show 2 * q + 1 ≤ p by omega)] using
      signedSum_card Finset.univ a (fun j _ => hnz j) (by omega)
  have hs (x : ZMod p) (hx : x ∈ F) : cyclicDistance x < q := by
    obtain ⟨c, hc, hx'⟩ := mem_signedSum Finset.univ a hx
    choose k hk hcast using fun j => signedInt (hc j)
    let v (j : Fin q) (i : Fin m) := k j * z j i
    let u (i : Fin m) := ∑ j : Fin q, v j i
    have hv (j i) : (v j i).natAbs ≤ 1 := by
      change (k j * z j i).natAbs ≤ 1
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hk j) ((hz j).2.1 i)
    have hu (i) : (u i).natAbs ≤ q := by
      apply (natAbs_sum_le _ _).trans
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) => hv j i)
    have hmem (i) (j) (hi : i ∈ T j) : (u i).natAbs ≤ 1 := by
      apply (natAbs_sum_le _ _).trans
      rw [Finset.sum_eq_single j]
      · exact hv j i
      · intro l _ hlj
        obtain ⟨e, he⟩ := (hz l).2.2
        have hnot : i ∉ T l := fun hil => Finset.disjoint_left.mp (hT j l hlj.symm) hi hil
        have hiz : z l i = 0 := he i hnot (fun x _ hx => by
          exact Finset.disjoint_left.mp (hR j) hi (hx ▸ x.property))
        simp [v, hiz]
      · simp
    have hpair (i i' : Fin m) (hne : i ≠ i') (hi : ∀ j, i ∉ T j)
        (hi' : ∀ j, i' ∉ T j) : (u i).natAbs + (u i').natAbs ≤ q := by
      have hh (j : Fin q) : (v j i).natAbs + (v j i').natAbs ≤ 1 := by
        obtain ⟨e, he⟩ := (hz j).2.2
        cases e with
        | none =>
          have h₁ := he i (hi j) (by simp)
          have h₂ := he i' (hi' j) (by simp)
          simp [v, h₁, h₂]
        | some e =>
          by_cases h : i = e.val
          · have hh' : z j i' = 0 := he i' (hi' j) (by simpa using fun h' => hne (h.trans h'.symm))
            simpa [v, hh'] using hv j i
          · have hh' : z j i = 0 := he i (hi j) (by simpa using h)
            simpa [v, hh'] using hv j i'
      apply (Nat.add_le_add (natAbs_sum_le _ _) (natAbs_sum_le _ _)).trans
      rw [← Finset.sum_add_distrib]
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) => hh j)
    have hdist (i) : cyclicDistance (castWord (p := p) u i) ≤ (u i).natAbs :=
      distance_intCast_le (p := p) (u i) ((hu i).trans_lt (show q < p by omega))
    have hthreshold : AtMostOneThreshold q (castWord (p := p) u) := by
      refine ⟨fun i => (hdist i).trans (hu i), ?_⟩
      intro i i' hi hi'
      by_contra hne
      have hni (j) : i ∉ T j := fun hm => by have := hmem i j hm; have := hdist i; omega
      have hni' (j) : i' ∉ T j := fun hm => by have := hmem i' j hm; have := hdist i'; omega
      have := hpair i i' hne hni hni'
      have := hdist i
      have := hdist i'
      omega
    have heq : castWord (p := p) u = ∑ j : Fin q, c j • castWord (z j) := by
      ext i
      simp [castWord, u, v, hcast, smul_eq_mul]
    have hker : A (castWord u) = 0 := by
      simp [heq, (fun j => (hz j).1)]
    have hvalue : row (castWord u) = x := by
      rw [heq, map_sum, hx']
      simp [a, smul_eq_mul]
    rw [← hvalue]
    exact h _ hker hthreshold
  have := card_ltThreshold F hs
  omega

end PrimeAffine
