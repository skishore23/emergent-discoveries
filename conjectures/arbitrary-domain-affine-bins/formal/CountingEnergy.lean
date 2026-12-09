import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

namespace ArbitraryAffineEnergy

variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]

def diffCount (A : Finset G) (t : G) : ℕ :=
  ((A ×ˢ A).filter fun ab => ab.1 - ab.2 = t).card

def sumCount (A B : Finset G) (t : G) : ℕ :=
  ((A ×ˢ B).filter fun ab => ab.1 + ab.2 = t).card

def energy (A : Finset G) : ℕ := ∑ t : G, diffCount A t ^ 2

def passing (A B C : Finset G) (z : G) : ℕ :=
  ((A ×ˢ B).filter fun ab => z + (ab.1 + ab.2) ∈ C).card

private theorem sum_energy_eq (A B : Finset G) :
    (∑ t : G, sumCount A B t ^ 2) = ∑ t : G, diffCount A t * diffCount B t := by
  classical
  let s := ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
    (fun u => u.1.1 + u.1.2 = u.2.1 + u.2.2)
  let t := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter
    (fun u => u.1.1 - u.1.2 = u.2.1 - u.2.2)
  have hs : (∑ v : G, sumCount A B v ^ 2) = s.card := by
    rw [card_eq_sum_card_fiberwise (t := (univ : Finset G)) (f := fun u => u.1.1 + u.1.2) (s := s) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro v _
    simp only [s, sumCount, pow_two, ← card_product]
    congr 1
    ext u
    simp only [mem_filter, mem_product]
    grind
  have ht : (∑ v : G, diffCount A v * diffCount B v) = t.card := by
    rw [card_eq_sum_card_fiberwise (t := (univ : Finset G)) (f := fun u => u.1.1 - u.1.2) (s := t) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro v _
    simp only [t, diffCount, ← card_product]
    congr 1
    ext u
    simp only [mem_filter, mem_product]
    grind
  rw [hs, ht]
  refine card_bij' (fun x _ => ((x.1.1, x.2.1), (x.2.2, x.1.2)))
    (fun x _ => ((x.1.1, x.2.2), (x.1.2, x.2.1))) ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx
    simp only [s, t, mem_filter, mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.1,hx.1.2.1⟩,⟨hx.1.2.2,hx.1.1.2⟩⟩,
      by rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using hx.2⟩
  · rintro ⟨⟨a,c⟩,⟨d,b⟩⟩ hx
    simp only [s, t, mem_filter, mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.1,hx.1.2.2⟩,⟨hx.1.1.2,hx.1.2.1⟩⟩,
      by have h := sub_eq_sub_iff_add_eq_add.mp hx.2
         simpa [add_comm] using h⟩

theorem cross_energy_le (A B : Finset G) :
    (∑ t : G, sumCount A B t ^ 2) ^ 2 ≤ energy A * energy B := by
  rw [sum_energy_eq, energy, energy]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

theorem passing_pow_four_le (A B C : Finset G) (z : G) :
    passing A B C z ^ 4 ≤ C.card ^ 2 * (energy A * energy B) := by
  let C' := C.map ⟨fun t => t - z, sub_left_injective⟩
  have hC : C'.card = C.card := card_map _
  have hpass : passing A B C z = ∑ t ∈ C', sumCount A B t := by
    simp only [passing, sumCount]
    rw [sum_card_fiberwise_eq_card_filter (A ×ˢ B) C' (fun ab => ab.1 + ab.2)]
    congr 1
    ext ab
    simp [C', sub_eq_iff_eq_add, add_comm]
  have h : passing A B C z ^ 2 ≤ C.card * ∑ t : G, sumCount A B t ^ 2 := by
    rw [hpass, ← hC]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ C')))
    simpa using (sum_mul_sq_le_sq_mul_sq C' (fun _ => (1 : ℕ)) (sumCount A B))
  calc
    passing A B C z ^ 4 = (passing A B C z ^ 2) ^ 2 := by ring
    _ ≤ (C.card * ∑ t : G, sumCount A B t ^ 2) ^ 2 := Nat.pow_le_pow_left h _
    _ ≤ C.card ^ 2 * (energy A * energy B) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (cross_energy_le A B)


def interval (p q : ℕ) : Finset (ZMod p) := (range q).image fun i : ℕ => (i : ZMod p)

def intervalBox (p q k : ℕ) : Finset (Fin k → ZMod p) :=
  Fintype.piFinset fun _ => interval p q

theorem card_interval {p q : ℕ} (h : q ≤ p) : (interval p q).card = q := by
  rw [interval, card_image_of_injOn, card_range]
  intro a ha b hb e
  have h1 := mem_range.mp ha
  have h2 := mem_range.mp hb
  simpa [ZMod.val_natCast_of_lt (h1.trans_le h), ZMod.val_natCast_of_lt (h2.trans_le h)]
    using congrArg ZMod.val e

@[simp] theorem card_intervalBox {p q k : ℕ} (h : q ≤ p) :
    (intervalBox p q k).card = q ^ k := by
  simp [intervalBox, card_interval h]

private theorem sumCount_interval_cast {p q a : ℕ} (hp : 2*q < p) (ha : a < p) :
    sumCount (interval p q) (interval p q) (a : ZMod p) = min q (a+1) - (a+1-q) := by
  classical
  rw [sumCount, ← Nat.card_Ico]
  refine card_bij' (fun x _ => x.1.val) (fun i _ => ((i : ZMod p), ((a-i : ℕ) : ZMod p)))
    ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_filter.mp hx with ⟨hx, he⟩
    rcases mem_product.mp hx with ⟨hx,hy⟩
    rcases mem_image.mp hx with ⟨i,hi,ei⟩
    rcases mem_image.mp hy with ⟨j,hj,ej⟩
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hsum : i+j = a := by
      have h := congrArg ZMod.val he
      rw [← ei, ← ej, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : i+j<p),
        ZMod.val_natCast_of_lt ha] at h
      exact h
    rw [← ei, ZMod.val_natCast_of_lt (by omega : i<p), mem_Ico]
    omega
  · intro i hi
    rw [mem_Ico] at hi
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,
        mem_image.mpr ⟨a-i,mem_range.mpr (by omega),rfl⟩⟩
    · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : i ≤ a)]
  · intro x hx
    rcases mem_filter.mp hx with ⟨hx, he⟩
    rcases mem_product.mp hx with ⟨hx,hy⟩
    rcases mem_image.mp hx with ⟨i,hi,ei⟩
    rcases mem_image.mp hy with ⟨j,hj,ej⟩
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hsum : i+j = a := by
      have h := congrArg ZMod.val he
      rw [← ei, ← ej, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : i+j<p),
        ZMod.val_natCast_of_lt ha] at h
      exact h
    rw [← ei, ZMod.val_natCast_of_lt (by omega : i<p), show a-i=j by omega]
    exact Prod.ext ei ej
  · intro a ha'
    rw [mem_Ico] at ha'
    exact ZMod.val_natCast_of_lt (by omega)


private theorem square_sum (q : ℕ) :
    6 * (∑ i ∈ range q, i^2) + 3*q^2 = q*(2*q^2+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    nlinarith [ih]

theorem energy_interval {p q : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : 2*q < p) :
    3 * energy (interval p q) = q * (2*q^2+1) := by
  classical
  let f := fun z : ZMod p => sumCount (interval p q) (interval p q) z ^ 2
  have hImage : (∑ z : ZMod p, f z) = ∑ a ∈ range (2*q-1), f (a : ZMod p) := by
    rw [← sum_image (s := range (2*q-1)) (g := fun a : ℕ => (a : ZMod p))]
    · apply (sum_subset (subset_univ _) _).symm
      intro z _ hz
      unfold f sumCount
      have hz' : ((interval p q ×ˢ interval p q).filter (fun ab => ab.1+ab.2=z)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ab hab
        rcases mem_filter.mp hab with ⟨hab, he⟩
        rcases mem_product.mp hab with ⟨ha,hb⟩
        rcases mem_image.mp ha with ⟨i,hi,ei⟩
        rcases mem_image.mp hb with ⟨j,hj,ej⟩
        apply hz
        refine mem_image.mpr ⟨i+j, mem_range.mpr ?_, ?_⟩
        · have := mem_range.mp hi
          have := mem_range.mp hj
          omega
        · simpa [Nat.cast_add, ei, ej] using he
      simp [hz']
    · intro i hi j hj e
      have := mem_range.mp hi
      have := mem_range.mp hj
      simpa [ZMod.val_natCast_of_lt (by omega : i<p),
        ZMod.val_natCast_of_lt (by omega : j<p)] using congrArg ZMod.val e
  have hSplit : (∑ a ∈ range (2*q-1), f (a : ZMod p)) =
      (∑ a ∈ range q, (a+1)^2) + ∑ a ∈ range (q-1), (q-1-a)^2 := by
    rw [show 2*q-1 = q+(q-1) by omega, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simp only [f, sumCount_interval_cast hp (by omega : i<p)]
      rw [show min q (i+1)-(i+1-q)=i+1 by omega]
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simp only [f, sumCount_interval_cast hp (by omega : q+i<p)]
      rw [show min q (q+i+1)-(q+i+1-q)=q-1-i by omega]
  have hAsc : (∑ a ∈ range q, (a+1)^2) = (∑ a ∈ range q, a^2) + q^2 := by
    rw [← sum_range_succ (f := fun a : ℕ => a^2)]
    rw [sum_range_succ']
    simp
  have hDesc : (∑ a ∈ range (q-1), (q-1-a)^2) = ∑ a ∈ range q, a^2 := by
    have he := sum_range_succ' (fun a : ℕ => a^2) (q-1)
    rw [show q-1+1=q by omega] at he
    rw [he]
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    refine sum_bij (fun i _ => q-2-i) ?_ ?_ ?_ ?_
    · intro i hi; have := mem_range.mp hi; exact mem_range.mpr (by omega)
    · intro i hi j hj e; have := mem_range.mp hi; have := mem_range.mp hj; omega
    · intro i hi; have := mem_range.mp hi
      exact ⟨q-2-i, mem_range.mpr (by omega), by omega⟩
    · intro i hi; have := mem_range.mp hi
      rw [show q-1-i = q-2-i+1 by omega]
  have he : energy (interval p q) = ∑ z : ZMod p, f z := by
    rw [energy, sum_energy_eq]
    simp only [pow_two]
  rw [he,hImage,hSplit,hAsc,hDesc]
  nlinarith [square_sum q]


private theorem diffCount_box {p q k : ℕ} [NeZero p] (z : Fin k → ZMod p) :
    diffCount (intervalBox p q k) z = ∏ i, diffCount (interval p q) (z i) := by
  classical
  let s := fun i : Fin k => ((interval p q ×ˢ interval p q).filter (fun ab => ab.1-ab.2=z i))
  show diffCount (intervalBox p q k) z = ∏ i, (s i).card
  rw [← Fintype.card_piFinset]
  unfold diffCount
  refine card_bij' (fun ab _ i => (ab.1 i, ab.2 i))
    (fun v _ => (fun i => (v i).1, fun i => (v i).2)) ?_ ?_ (by intros; rfl) (by intros; rfl)
  · intro ab h
    simp only [mem_filter, mem_product, intervalBox, Fintype.mem_piFinset] at h
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨mem_product.mpr ⟨h.1.1 i,h.1.2 i⟩, congrFun h.2 i⟩
  · intro v h
    have hv := Fintype.mem_piFinset.mp h
    simp only [s, mem_filter, mem_product] at hv
    simp only [mem_filter, mem_product, intervalBox, Fintype.mem_piFinset]
    exact ⟨⟨fun i => (hv i).1.1, fun i => (hv i).1.2⟩, funext fun i => (hv i).2⟩

theorem energy_intervalBox {p q k : ℕ} [NeZero p] :
    energy (intervalBox p q k) = energy (interval p q) ^ k := by
  classical
  simp only [energy, diffCount_box, ← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : ZMod p) => diffCount (interval p q) a ^ 2)]
  simp

theorem energy_map (A : Finset G) (e : G ≃+ G) :
    energy (A.map e.toEquiv.toEmbedding) = energy A := by
  classical
  unfold energy
  refine Fintype.sum_equiv e.symm _ _ (fun t => ?_)
  congr 1
  unfold diffCount
  refine card_bij' (fun ab _ => (e.symm ab.1,e.symm ab.2))
    (fun ab _ => (e ab.1,e ab.2)) ?_ ?_ ?_ ?_
  · intro ab h
    simp only [mem_filter, mem_product] at h ⊢
    refine ⟨⟨?_,?_⟩, ?_⟩
    · rcases mem_map.mp h.1.1 with ⟨v,hv,he⟩
      simpa [← he] using hv
    · rcases mem_map.mp h.1.2 with ⟨v,hv,he⟩
      simpa [← he] using hv
    · rw [← map_sub, h.2]
      rfl
  · intro ab h
    simp only [mem_filter, mem_product] at h ⊢
    refine ⟨⟨mem_map.mpr ⟨ab.1,h.1.1,rfl⟩,mem_map.mpr ⟨ab.2,h.1.2,rfl⟩⟩,?_⟩
    rw [← map_sub, h.2]
    exact e.apply_symm_apply t
  · intros; simp
  · intros; simp

theorem two_blocks {p q k : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : 2*q < p)
    (e₁ e₂ : (Fin k → ZMod p) ≃+ (Fin k → ZMod p))
    (C : Finset (Fin k → ZMod p)) (hc : C.card ≤ q^k) (z : Fin k → ZMod p) :
    8^k * passing ((intervalBox p q k).map e₁.toEquiv.toEmbedding)
      ((intervalBox p q k).map e₂.toEquiv.toEmbedding) C z ≤ 7^k * q^(2*k) := by
  let N := passing ((intervalBox p q k).map e₁.toEquiv.toEmbedding)
    ((intervalBox p q k).map e₂.toEquiv.toEmbedding) C z
  have h := passing_pow_four_le ((intervalBox p q k).map e₁.toEquiv.toEmbedding)
      ((intervalBox p q k).map e₂.toEquiv.toEmbedding) C z
  rw [energy_map, energy_map, energy_intervalBox] at h
  change N^4 ≤ _ at h
  change 8^k * N ≤ _
  have h1 : 4 * energy (interval p q) ≤ 3*q^3 := by
    have hh := energy_interval hq hp
    have ht : 4*q ≤ q^3 := by
      have := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hq 2)
      simpa [pow_succ, Nat.mul_comm] using this
    nlinarith [hh, ht]
  have h2 : (4^k)^2 * N^4 ≤ (q^k)^2 * ((3*q^3)^k)^2 := by
    have hy := Nat.pow_le_pow_left h1 k
    rw [mul_pow] at hy
    calc
      (4^k)^2 * N^4 ≤ (4^k)^2 * (C.card^2 * (energy (interval p q)^k * energy (interval p q)^k)) :=
        Nat.mul_le_mul_left _ h
      _ = C.card^2 * (4^k * energy (interval p q)^k)^2 := by ring
      _ ≤ (q^k)^2 * ((3*q^3)^k)^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (Nat.pow_le_pow_left hy 2)
  by_contra! hn
  have hneg := Nat.pow_lt_pow_left hn (by decide : (4:ℕ) ≠ 0)
  have hpos : 0 < (4^k)^2 := by positivity
  have hb : (8^k)^4 * (((q^k)^2) * ((3*q^3)^k)^2) ≤
      (4^k)^2 * (7^k * q^(2*k))^4 := by
    have hbase : (8^4 * 3^2 : ℕ)^k ≤ (4^2 * 7^4 : ℕ)^k :=
      Nat.pow_le_pow_left (by decide) _
    simp only [mul_pow] at hbase ⊢
    calc
      _ = ((8^4)^k * (3^2)^k) * (q^k)^8 := by
        simp only [← pow_mul, Nat.mul_comm k, Nat.mul_assoc]
        ring
      _ ≤ ((4^2)^k * (7^4)^k) * (q^k)^8 := Nat.mul_le_mul_right _ hbase
      _ = _ := by
        simp only [← pow_mul, Nat.mul_comm k, Nat.mul_assoc]
        ring
  have hh := Nat.mul_le_mul_left ((8^k)^4) h2
  have hs : (4^k)^2 * (8^k * N)^4 ≤ (4^k)^2 * (7^k * q^(2*k))^4 := by
    calc
      _ = (8^k)^4 * ((4^k)^2 * N^4) := by ring
      _ ≤ _ := hh.trans hb
  exact (Nat.mul_lt_mul_of_pos_left hneg hpos).not_ge hs

/-- The two-block bound counted on the original input pairs, before the changes of basis. -/
theorem two_blocks_preimage {p q k : ℕ} [NeZero p] (hq : 2 ≤ q) (hp : 2*q < p)
    (e₁ e₂ : (Fin k → ZMod p) ≃+ (Fin k → ZMod p))
    (C : Finset (Fin k → ZMod p)) (hc : C.card ≤ q^k) (z : Fin k → ZMod p) :
    8^k * (((intervalBox p q k) ×ˢ (intervalBox p q k)).filter
      (fun ab => z + (e₁ ab.1 + e₂ ab.2) ∈ C)).card ≤ 7^k * q^(2*k) := by
  classical
  have hc' : (((intervalBox p q k) ×ˢ (intervalBox p q k)).filter
      (fun ab => z + (e₁ ab.1 + e₂ ab.2) ∈ C)).card =
      passing ((intervalBox p q k).map e₁.toEquiv.toEmbedding)
        ((intervalBox p q k).map e₂.toEquiv.toEmbedding) C z := by
    unfold passing
    refine card_bij' (fun ab _ => (e₁ ab.1, e₂ ab.2))
      (fun ab _ => (e₁.symm ab.1, e₂.symm ab.2)) ?_ ?_ ?_ ?_
    · intro ab h
      simp only [mem_filter, mem_product] at h ⊢
      exact ⟨⟨mem_map.mpr ⟨ab.1, h.1.1, rfl⟩,
        mem_map.mpr ⟨ab.2, h.1.2, rfl⟩⟩, h.2⟩
    · intro ab h
      simp only [mem_filter, mem_product] at h ⊢
      rcases mem_map.mp h.1.1 with ⟨a, ha, ea⟩
      rcases mem_map.mp h.1.2 with ⟨b, hb, eb⟩
      change e₁ a = ab.1 at ea
      change e₂ b = ab.2 at eb
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← ea, AddEquiv.symm_apply_apply]; exact ha
      · rw [← eb, AddEquiv.symm_apply_apply]; exact hb
      · simpa only [AddEquiv.apply_symm_apply] using h.2
    · intros; simp
    · intros; simp
  rw [hc']
  exact two_blocks hq hp e₁ e₂ C hc z

end ArbitraryAffineEnergy
