import SemilinearSquareCombinatorics
import SemilinearSquareField
import Mathlib.Algebra.Order.Chebyshev

open Finset

namespace SemilinearSquare

/-- Ordered distinct pairs in the same fiber are bounded by the maximum fiber size
times the difference between the domain and image cardinalities. -/
theorem fiber_collision_budget {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (m : ℕ)
    (hm : ∀ b ∈ S.image f, (S.filter (fun a => f a = b)).card ≤ m) :
    (∑ b ∈ S.image f, (S.filter (fun a => f a = b)).card *
      ((S.filter (fun a => f a = b)).card - 1)) ≤
      m * (S.card - (S.image f).card) := by
  classical
  let n b := (S.filter fun a => f a = b).card
  have hn : ∑ b ∈ S.image f, n b = S.card :=
    by
      rw [sum_card_fiberwise_eq_card_filter (s := S) (t := S.image f) f]
      congr 1
      exact filter_eq_self.mpr (fun a ha => mem_image_of_mem f ha)
  have hp (b : β) (hb : b ∈ S.image f) : 0 < n b := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have he : (∑ b ∈ S.image f, (n b - 1)) + (S.image f).card = S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib, ← hn]
    exact sum_congr rfl fun b hb => by have := hp b hb; omega
  change (∑ b ∈ S.image f, n b * (n b - 1)) ≤ _
  rw [← Nat.eq_sub_of_add_eq he, mul_sum]
  exact sum_le_sum fun b hb => Nat.mul_le_mul_right _ (hm b hb)

/-- There is at most one fitting relative per allowed exponent. -/
theorem relative_fiber_card_le {K : Type*} [Field K] [CharP K 2]
    [DecidableEq K] {m : ℕ} (T : Finset (K ≃ K)) (tag : (K ≃ K) → Fin m)
    (htag : ∀ h ∈ T, ∃ a b : K, ∀ y, h y = a * y ^ (2 ^ (tag h).val) + b)
    {x y u v : K} (hxy : x ≠ y) :
    (T.filter (fun (h : K ≃ K) => h x = u ∧ h y = v)).card ≤ m := by
  classical
  let S := T.filter (fun (h : K ≃ K) => h x = u ∧ h y = v)
  have hi : Set.InjOn tag S := by
    intro h hh g hg he
    obtain ⟨hhT, hh'⟩ := mem_filter.mp hh
    obtain ⟨hgT, hg'⟩ := mem_filter.mp hg
    obtain ⟨a, b, ha⟩ := htag h hhT
    obtain ⟨c, d, hc⟩ := htag g hgT
    rw [← he] at hc
    obtain ⟨hab, hbd⟩ := fixed_exponent_coefficients (tag h).val hxy
      ((ha x).symm.trans (hh'.1.trans (hg'.1.symm.trans (hc x))))
      ((ha y).symm.trans (hh'.2.trans (hg'.2.symm.trans (hc y))))
    ext z
    rw [ha, hc, hab, hbd]
  calc
    _ = (S.image tag).card := (card_image_of_injOn hi).symm
    _ ≤ m := by simpa using (card_le_univ (s := S.image tag))


def relativeOutput {K : Type*} (hs : (K ≃ K) × Distinct K) : Square K :=
  (hs.2.1, (hs.1 hs.2.1.1, hs.1 hs.2.1.2))

/-- The bound on fitting relatives applies directly to fibers of the incidence map. -/
theorem incidence_fiber_card_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (T : Finset (K ≃ K)) (tag : (K ≃ K) → Fin m)
    (htag : ∀ h ∈ T, ∃ a b : K, ∀ y, h y = a * y ^ (2 ^ (tag h).val) + b)
    {z : Square K} (hz : z.1.1 ≠ z.1.2) :
    ((T ×ˢ (univ : Finset (Distinct K))).filter (fun hs => relativeOutput hs = z)).card ≤ m := by
  let S := (T ×ˢ (univ : Finset (Distinct K))).filter (fun hs => relativeOutput hs = z)
  have hs (a : (K ≃ K) × Distinct K) (ha : a ∈ S) :
      a.1 ∈ T ∧ a.2.1 = z.1 ∧ a.1 z.1.1 = z.2.1 ∧ a.1 z.1.2 = z.2.2 := by
    obtain ⟨hmem, he⟩ := mem_filter.mp ha
    have hfst := congrArg Prod.fst he
    change a.2.1 = z.1 at hfst
    have hsnd := congrArg Prod.snd he
    change (a.1 a.2.1.1, a.1 a.2.1.2) = z.2 at hsnd
    rw [hfst] at hsnd
    exact ⟨(mem_product.mp hmem).1, hfst, congrArg Prod.fst hsnd, congrArg Prod.snd hsnd⟩
  have hi : Set.InjOn Prod.fst S := fun a ha b hb h =>
    Prod.ext h (Subtype.ext ((hs a ha).2.1.trans (hs b hb).2.1.symm))
  calc
    S.card = (S.image Prod.fst).card := (card_image_of_injOn hi).symm
    _ ≤ (T.filter (fun h => h z.1.1 = z.2.1 ∧ h z.1.2 = z.2.2)).card := by
      apply card_le_card
      intro h hh
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
      exact mem_filter.mpr ⟨(hs a ha).1, (hs a ha).2.2⟩
    _ ≤ m := relative_fiber_card_le T tag htag hz

theorem incidence_collision_budget {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (T : Finset (K ≃ K)) (tag : (K ≃ K) → Fin m)
    (htag : ∀ h ∈ T, ∃ a b : K, ∀ y, h y = a * y ^ (2 ^ (tag h).val) + b) :
    let S := T ×ˢ (univ : Finset (Distinct K))
    let I := S.image relativeOutput
    let b := fun z => (S.filter (fun hs => relativeOutput hs = z)).card
    (∑ z ∈ I, b z * (b z - 1)) ≤ m * (S.card - I.card) := by
  dsimp
  apply fiber_collision_budget
  intro z hz
  obtain ⟨⟨h, s⟩, _, rfl⟩ := mem_image.mp hz
  exact incidence_fiber_card_le T tag htag s.2


def orderedCollisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) : Finset (α × α) :=
  S.offDiag.filter (fun ab => f ab.1 = f ab.2)

theorem card_orderedCollisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    (orderedCollisions S f).card =
      ∑ b ∈ S.image f, (S.filter (fun a => f a = b)).card *
        ((S.filter (fun a => f a = b)).card - 1) := by
  have hmaps : (↑(orderedCollisions S f) : Set (α × α)).MapsTo
      (fun ab => f ab.1) (↑(S.image f) : Set β) := by
    intro ab hab
    exact mem_image_of_mem f (mem_offDiag.mp (mem_filter.mp hab).1).1
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro b _
  have he : ((orderedCollisions S f).filter (fun ab => f ab.1 = b)) =
      (S.filter (fun a => f a = b)).offDiag := by
    ext ab
    simp only [orderedCollisions, mem_filter, mem_offDiag]
    constructor
    · rintro ⟨⟨⟨ha, hb, hn⟩, he⟩, hv⟩
      exact ⟨⟨ha, hv⟩, ⟨hb, he.symm.trans hv⟩, hn⟩
    · rintro ⟨⟨ha, hv⟩, ⟨hb, hw⟩, hn⟩
      exact ⟨⟨⟨ha, hb, hn⟩, hv.trans hw.symm⟩, hv⟩
  rw [he, offDiag_card, Nat.mul_sub_left_distrib, mul_one]


theorem orderedCollisions_le_of_fiber_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (Q : ℕ)
    (hQ : ∀ b ∈ S.image f, (S.filter (fun a => f a = b)).card ≤ Q) :
    (orderedCollisions S f).card ≤ S.card * (Q - 1) := by
  rw [card_orderedCollisions, card_eq_sum_card_image f S, sum_mul]
  exact sum_le_sum fun b hb => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hQ b hb) _)

/-- A mixed-exponent norm-one relative has at most q(Q−1) ordered distinct
input pairs with the same displacement, including displacement zero. -/
theorem mixed_displacement_pairs_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m r : ℕ} (hK : Fintype.card K = 2 ^ m) {a b : K} (ha : a ≠ 0)
    (hn : a ^ normPower m r = 1) :
    (orderedCollisions (univ : Finset K) (fun y => (a * y ^ (2 ^ r) + b) - y)).card ≤
      Fintype.card K * (2 ^ (m.gcd r) - 1) := by
  let f (y : K) := a * y ^ (2 ^ r) + b - y
  have hnorm : ((1 : K) / a) ^ normPower m r = 1 := by rw [div_pow, one_pow, hn, div_one]
  have hf (c : K) : (univ.filter (fun y => f y = c)).card ≤ 2 ^ (m.gcd r) := by
    have he (y : K) : f y = c ↔ a * y ^ (2 ^ r) + b = (1 : K) * y + c := by
      dsimp [f]
      rw [one_mul, sub_eq_iff_eq_add, add_comm c y]
    have hc := affine_semilinear_agreement_card ha (one_ne_zero : (1 : K) ≠ 0) hK hnorm
      (b := b) (d := c)
    have hsub := Nat.card_congr (Equiv.subtypeEquivRight he)
    have hfin : (univ.filter (fun y => f y = c)).card = Nat.card {y : K // f y = c} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hfin, hsub]
    rcases hc with hc | hc <;> rw [hc]
    · exact Nat.zero_le _
  simpa only [card_univ] using orderedCollisions_le_of_fiber_le univ f _ (fun c _ => hf c)

theorem mixed_displacement_injective_of_norm_ne_one {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m r : ℕ} (hK : Fintype.card K = 2 ^ m) {a b : K} (ha : a ≠ 0)
    (hn : a ^ normPower m r ≠ 1) :
    Function.Injective (fun y : K => (a * y ^ (2 ^ r) + b) - y) := by
  have hnorm : ((1 : K) / a) ^ normPower m r ≠ 1 := by
    intro h
    rw [div_pow, one_pow, div_eq_iff (pow_ne_zero _ ha), one_mul] at h
    exact hn h.symm
  have he (y : K) : (a * y ^ (2 ^ r) + b) - y =
      a * differences r ((1 : K) / a) y + b := by
    change _ = a * (y ^ (2 ^ r) - 1 / a * y) + b
    field_simp [ha]
    ring
  simp only [he]
  exact (add_left_injective b).comp
    ((mul_right_injective₀ ha).comp (differences_injective_of_norm_ne_one (one_div_ne_zero ha) hK hnorm))

end SemilinearSquare
