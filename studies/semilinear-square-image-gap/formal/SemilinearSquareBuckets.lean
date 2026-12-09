import SemilinearSquareBudget
import Mathlib.Algebra.Group.Fin.Basic

open Finset

namespace SemilinearSquare

private def matched {K J : Type*} [Fintype K] [DecidableEq J]
    (tag : K → J) (σ : J → J) : Finset (K × K) :=
  univ.filter fun p => tag p.2 = σ (tag p.1)

private theorem matched_card {K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    (tag : K → J) (σ : J → J) :
    let w := fun j => (univ.filter fun x => tag x = j).card
    (matched tag σ).card = ∑ j, w j * w (σ j) := by
  dsimp only
  rw [card_eq_sum_card_fiberwise (f := fun p : K × K => tag p.1)
    (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  rw [← card_product]
  congr 1
  ext p
  simp [matched, and_comm]
  aesop

private theorem matched_diag_card {K J : Type*} [Fintype K] [DecidableEq K] [DecidableEq J]
    (tag : K → J) :
    ((matched tag id).filter fun p => p.1 = p.2).card = Fintype.card K := by
  let emb : K ↪ (K × K) := ⟨fun x => (x, x), fun _ _ h => congrArg Prod.fst h⟩
  have he : (matched tag id).filter (fun p => p.1 = p.2) = univ.map emb := by
    ext ⟨x, y⟩
    constructor
    · intro hp
      have hxy := (mem_filter.mp hp).2
      change x = y at hxy
      subst y
      exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
    · intro hp
      obtain ⟨z, _, h⟩ := mem_map.mp hp
      change (z, z) = (x, y) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  rw [he, card_map, card_univ]

theorem exponentDifference_add_eq {m : ℕ} [NeZero m] (i j r : Fin m) :
    exponentDifference i j = r ↔ j = i + r := by
  constructor
  · intro h
    have he := exponentDifference_add i j
    rw [h] at he
    apply Fin.ext
    change j.val = (i.val + r.val) % m
    rcases he with he | he
    · rw [Nat.add_comm, he, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.add_comm, he, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  · intro h
    have hm := (exponentDifference_add i j)
    have hval : (i + exponentDifference i j).val = j.val := by
      change (i.val + (exponentDifference i j).val) % m = j.val
      rcases hm with hm | hm
      · rw [Nat.add_comm, hm, Nat.mod_eq_of_lt j.isLt]
      · rw [Nat.add_comm, hm, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    exact add_left_cancel ((Fin.ext hval).trans h)

def mixedRows {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (a : K → K) (e : K → Fin m) (r : Fin m) : Finset (K × K) :=
  univ.filter fun p =>
    exponentDifference (e p.1) (e p.2) = r ∧
      (a p.1) ^ normPower m r.val = (a p.2) ^ normPower m r.val

def sameRows {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (a : K → K) (e : K → Fin m) (r : Fin m) : Finset (K × K) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ e p.1 = e p.2 ∧
    (a p.1) ^ normPower m r.val = (a p.2) ^ normPower m r.val

theorem mixedRows_card_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (a : K → K) (e : K → Fin m) (r : Fin m) :
    (mixedRows a e r).card ≤ (sameRows a e r).card + Fintype.card K := by
  let : NeZero m := ⟨Nat.ne_zero_of_lt r.isLt⟩
  let tag (x : K) := (e x, (a x) ^ normPower m r.val)
  let σ : Fin m × K ≃ Fin m × K := (Equiv.addRight r).prodCongr (Equiv.refl K)
  have hm : mixedRows a e r = matched tag σ := by
    ext p
    simp [mixedRows, matched, tag, σ, exponentDifference_add_eq, @eq_comm K]
  have hs : sameRows a e r = (matched tag id).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp [sameRows, matched, tag, and_comm, and_left_comm, @eq_comm K, @eq_comm (Fin m)]
  have h := card_filter_add_card_filter_not (s := matched tag id)
    (p := fun p => p.1 = p.2)
  rw [matched_diag_card, ← hs, Nat.add_comm] at h
  rw [hm, h, matched_card, matched_card]
  simpa only [id_eq, pow_two] using
    shifted_bucket_count_le σ (fun j => (univ.filter fun x => tag x = j).card)


noncomputable def rowRelative {K : Type*} [Fintype K] (f : K → K → K)
    (hf : ∀ x, Function.Injective (f x)) (p : K × K) : K ≃ K :=
  (rowEquiv f hf p.1).symm.trans (rowEquiv f hf p.2)

private def NormForm {K : Type*} [Field K] (m r j : ℕ) (h : K ≃ K) : Prop :=
  ∃ A B : K, A ≠ 0 ∧ A ^ normPower m r = 1 ∧ ∀ y, h y = A * y ^ (2 ^ j) + B

private theorem same_form_agreement {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {m r j : ℕ} {h k : K ≃ K}
    (hh : NormForm m r j h) (hk : NormForm m r j k) (hne : h ≠ k) :
    agreement (fun (w : K ≃ K) x => w x) h k ≤ 1 := by
  obtain ⟨a, b, _, _, ha⟩ := hh
  obtain ⟨c, d, _, _, hc⟩ := hk
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have he (z : K) (hz : h z = k z) :
      a * z ^ (2 ^ j) + b = c * z ^ (2 ^ j) + d :=
    (ha z).symm.trans (hz.trans (hc z))
  obtain ⟨rfl, rfl⟩ := fixed_exponent_coefficients j hxy
    (he x (mem_filter.mp hx).2) (he y (mem_filter.mp hy).2)
  exact hne (Equiv.ext fun z => (ha z).trans (hc z).symm)

private theorem cross_form_agreement {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {m r : ℕ} (hK : Fintype.card K = 2 ^ m) {h k : K ≃ K}
    (hh : NormForm m r 0 h) (hk : NormForm m r r k) :
    agreement (fun (w : K ≃ K) x => w x) h k = 0 ∨
      agreement (fun (w : K ≃ K) x => w x) h k = 2 ^ (m.gcd r) := by
  obtain ⟨c, d, hc, hcn, he⟩ := hh
  obtain ⟨a, b, ha, han, hf⟩ := hk
  have hn : (c / a) ^ normPower m r = 1 := by rw [div_pow, hcn, han, div_one]
  have hi (y : K) : h y = k y ↔ a * y ^ (2 ^ r) + b = c * y + d := by
    rw [he, hf, pow_zero, pow_one, eq_comm]
  have hc' := affine_semilinear_agreement_card ha hc hK hn (b := b) (d := d)
  have hh' : agreement (fun (w : K ≃ K) x => w x) h k =
      Nat.card {y : K // a * y ^ (2 ^ r) + b = c * y + d} := by
    unfold agreement
    rw [← Nat.card_congr (Equiv.subtypeEquivRight hi), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rwa [hh']

theorem mixed_bucket_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m s : ℕ} (hK : Fintype.card K = 2 ^ m)
    (a b : K → K) (e : K → Fin m) (ha : ∀ x, a x ≠ 0)
    (hs : Fintype.card K ≤ s ^ 4)
    (hΔ : deficit (localTable a b e) ≤ 3 * Fintype.card K ^ 3)
    (r : Fin m) (hr : 0 < r.val) :
    (mixedRows a e r).card * Fintype.card K * (2 ^ (m.gcd r.val) - 1) ≤
      14 * (m + 1) * s ^ 11 := by
  let f := localTable a b e
  let hf := row_injective a b e ha
  let T := relatives f hf
  let g := rowRelative f hf
  let U := (sameRows a e r).image g
  let V := (mixedRows a e r).image g
  let q := Fintype.card K
  let Q := 2 ^ (m.gcd r.val)
  let R := (mixedRows a e r).card
  let D := Fintype.card (Distinct K) + 1 - T.card
  let P := (orderedCollisions (T ×ˢ (univ : Finset (Distinct K))) relativeOutput).card
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hQq : Q ^ 2 ≤ q := by
    change Q ^ 2 ≤ Fintype.card K
    rw [hK]
    exact proper_degree_power_le hr r.isLt
  have hQs : Q ≤ s ^ 2 := by
    by_contra! h
    have h' := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [← pow_mul] at h'
    exact (not_lt_of_ge (hQq.trans hs)) h'
  have hsubset (S : Finset (K × K)) : S.image g ⊆ T := by
    intro h hh
    obtain ⟨p, _, rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨p, mem_univ _, rfl⟩
  have hnU (h : K ≃ K) (hh : h ∈ U) : NormForm m r.val 0 h := by
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := mem_image.mp hh
    obtain ⟨_, he, hn⟩ := (mem_filter.mp hp).2
    change e x = e z at he
    let A := a z / a x
    have hform (y : K) : g (x, z) y = A * y ^ (2 ^ (0 : ℕ)) + (b z - A * b x) := by
      have hform := relative_apply hK a b e ha x z y
      dsimp only at hform
      simpa [g, f, rowRelative, exponentDifference, he, A] using hform
    exact ⟨A, b z - A * b x, div_ne_zero (ha z) (ha x),
      by dsimp [A]; rw [div_pow, hn, div_self (pow_ne_zero _ (ha z))], hform⟩
  have hnV (h : K ≃ K) (hh : h ∈ V) : NormForm m r.val r.val h := by
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := mem_image.mp hh
    obtain ⟨he, hn⟩ := (mem_filter.mp hp).2
    change exponentDifference (e x) (e z) = r at he
    let A := a z / (a x) ^ (2 ^ r.val)
    refine ⟨A, b z - A * (b x) ^ (2 ^ r.val),
      div_ne_zero (ha z) (pow_ne_zero _ (ha x)), (relative_norm_one_iff (ha x) hK).mpr hn.symm, ?_⟩
    intro y
    have hform := relative_apply hK a b e ha x z y
    dsimp only at hform
    rw [he] at hform
    exact hform
  have huv : Disjoint U V := by
    apply disjoint_left.mpr
    intro h hu hv
    rcases cross_form_agreement hK (hnU h hu) (hnV h hv) with hz | he
    · have hself : agreement (fun (w : K ≃ K) x => w x) h h = q := by simp [agreement, q]
      omega
    · have hself : agreement (fun (w : K ≃ K) x => w x) h h = q := by simp [agreement, q]
      rw [hself] at he
      have hEq : q = Q := he
      rw [← hEq] at hQq
      nlinarith
  have hDU : (sameRows a e r).card ≤ U.card + D :=
    relative_duplicate_budget f hf _ (fun p hp => (mem_filter.mp hp).2.1)
  have hDV : R ≤ V.card + D := by
    apply relative_duplicate_budget f hf
    intro p hp he
    have h := (mem_filter.mp hp).2.1
    simp [exponentDifference, he, Fin.ext_iff] at h
    omega
  have hcount := mixedRows_card_le a e r
  obtain ⟨hD, hP⟩ := square_collision_budgets hK a b e ha hΔ
  apply norm_bucket_error hs hQs hD hP
  intro hlarge
  change 2 * q ≤ R - (q + D) at hlarge
  change R ≤ (sameRows a e r).card + q at hcount
  have hwU : R - (q + D) ≤ U.card := by omega
  have hwV : R - (q + D) ≤ V.card := by omega
  exact bucket_square_of_cross_agreements T U V (hsubset _) (hsubset _) huv q Q _ rfl
    (by omega) hQ hwU hwV hlarge
    (fun h hh k hk => same_form_agreement (hnU h hh) (hnU k hk))
    (fun h hh k hk => same_form_agreement (hnV h hh) (hnV k hk))
    (fun h hh k hk => cross_form_agreement hK (hnU h hh) (hnV k hk))

end SemilinearSquare
