import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace SparseInverseCount

abbrev Letter := ZMod 5
abbrev Word (I : Type*) := I → Letter

def adjacent (s : Letter) : Finset Letter := {s, s + 1}

@[simp] theorem card_adjacent (s : Letter) : (adjacent s).card = 2 := by
  have h : s ≠ s + 1 := by
    intro he
    have hh := congrArg (· - s) he
    have h₀ : (0 : Letter) = 1 := by simpa [add_sub_cancel_left] using hh
    exact (by decide : (0 : Letter) ≠ 1) h₀
  simp [adjacent, h]

def window {I : Type*} [Fintype I] [DecidableEq I] (w : Word I) : Finset (Word I) :=
  Fintype.piFinset fun j => adjacent (w j)

@[simp] theorem card_window {I : Type*} [Fintype I] [DecidableEq I] (w : Word I) :
    (window w).card = 2^(Fintype.card I) := by simp [window]

def occupants {I : Type*} [Fintype I] [DecidableEq I]
    (B : Finset (Word I)) (w : Word I) : Finset (Word I) := B ∩ window w

theorem sum_occupants {I : Type*} [Fintype I] [DecidableEq I] (B : Finset (Word I)) :
    (∑ w : Word I, (occupants B w).card) = B.card * 2^(Fintype.card I) := by
  classical
  let starts (x : Word I) := Fintype.piFinset (fun j => ({x j, x j - 1} : Finset Letter))
  have hmem (x w : Word I) : x ∈ window w ↔ w ∈ starts x := by
    simp only [window, starts, Fintype.mem_piFinset, adjacent, mem_insert, mem_singleton]
    constructor <;> intro h j <;> rcases h j with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (eq_sub_iff_add_eq.mpr h'.symm)
    · exact Or.inl h'.symm
    · exact Or.inr (eq_sub_iff_add_eq.mp h').symm
  have hc (x : Word I) : (starts x).card = 2^(Fintype.card I) := by
    have hh (a : Letter) : a ≠ a - 1 := by
      intro he
      have hz := (eq_sub_iff_add_eq.mp he)
      exact (by decide : (1 : Letter) ≠ 0) (add_left_cancel (by simpa using hz : a + 1 = a + 0))
    simp [starts, hh]
  calc
    (∑ w : Word I, (occupants B w).card) =
        ∑ w : Word I, ∑ x ∈ B, (if x ∈ window w then 1 else 0) := by
      apply sum_congr rfl
      intro w _
      have he : occupants B w = B.filter (fun x => x ∈ window w) := by
        ext x
        simp [occupants]
      rw [he, card_eq_sum_ones, sum_filter]
    _ = ∑ x ∈ B, ∑ w : Word I, (if w ∈ starts x then 1 else 0) := by
      rw [sum_comm]
      simp only [hmem]
    _ = _ := by
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, hc]
      simp [Nat.mul_comm]

section Partition

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (J : R → Finset I)

def Rest := {j : I // ∀ i, j ∉ J i}

noncomputable instance : Fintype (Rest J) := by
  classical
  unfold Rest
  infer_instance

noncomputable def partitionEquiv
    (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    ((Σ i, ↥(J i)) ⊕ Rest J) ≃ I := by
  classical
  refine Equiv.ofBijective (Sum.elim (fun a : Σ i, ↥(J i) => a.2.val)
    (fun a : Rest J => a.val)) ⟨?_, ?_⟩
  · intro a b h
    rcases a with ⟨i,a⟩ | a <;> rcases b with ⟨j,b⟩ | b
    · change a.val = b.val at h
      have hij : i = j := by
        by_contra hn
        exact (Finset.disjoint_left.mp (hd i j hn) a.property (h ▸ b.property)).elim
      subst j
      cases Subtype.ext h
      rfl
    · change a.val = b.val at h
      exact (b.property i (h ▸ a.property)).elim
    · change a.val = b.val at h
      exact (a.property j (h.symm ▸ b.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro j
    by_cases h : ∃ i, j ∈ J i
    · obtain ⟨i,hi⟩ := h
      exact ⟨Sum.inl ⟨i,⟨j,hi⟩⟩,rfl⟩
    · exact ⟨Sum.inr ⟨j,fun i hi => h ⟨i,hi⟩⟩,rfl⟩

theorem partition_card (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    Fintype.card I = (∑ i, (J i).card) + Fintype.card (Rest J) := by
  classical
  simpa [Fintype.card_sum, Fintype.card_sigma] using
    (Fintype.card_congr (partitionEquiv J hd)).symm

def restrictTo (i : R) (x : Word I) : Word (↥(J i)) := fun j => x j.val

/-- An occupancy cap for each disjoint group. The missing word may depend
on the entire window, even though the window pattern is fixed locally. -/
def LocalLoss (B : Finset (Word I)) (pattern : ∀ i, Word (↥(J i))) : Prop :=
  ∀ (w : Word I) i, restrictTo J i w = pattern i →
    ∃ a ∈ window (pattern i), ∀ x ∈ occupants B w, restrictTo J i x ≠ a


noncomputable def split
    (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    Word I ≃ (∀ i, Word (↥(J i))) × Word (Rest J) :=
  ((Equiv.arrowCongr (partitionEquiv J hd).symm (Equiv.refl Letter)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    ((Equiv.piCurry (fun _ _ => Letter)).prodCongr (Equiv.refl _))

omit [Fintype I] in
@[simp] theorem split_fst (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (x : Word I) : (split J hd x).1 = fun i => restrictTo J i x := rfl

omit [Fintype I] in
@[simp] theorem split_snd (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (x : Word I) : (split J hd x).2 = fun j => x j.val := rfl

noncomputable def cap (i : R) (t u : Word (↥(J i))) : ℕ :=
  2^(J i).card - if u = t then 1 else 0

omit [Fintype R] [DecidableEq R] in
theorem localLoss_of_conflict {B : Finset (Word I)} {pattern : ∀ i, Word (↥(J i))}
    (a b : ∀ i, Word (↥(J i))) (ha : ∀ i, a i ∈ window (pattern i))
    (hb : ∀ i, b i ∈ window (pattern i))
    (h : ∀ w i, restrictTo J i w = pattern i →
      ∀ x ∈ occupants B w, ∀ y ∈ occupants B w,
        restrictTo J i x = a i → restrictTo J i y = b i → False) :
    LocalLoss J B pattern := by
  classical
  intro w i hw
  by_cases hx : ∃ x ∈ occupants B w, restrictTo J i x = a i
  · obtain ⟨x,hx,he⟩ := hx
    exact ⟨b i, hb i, fun y hy hey => h w i hw x hx y hy he hey⟩
  · exact ⟨a i, ha i, fun x hx' he => hx ⟨x,hx',he⟩⟩

theorem window_cap (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {B : Finset (Word I)} {pattern : ∀ i, Word (↥(J i))}
    (hl : LocalLoss J B pattern) (w : Word I) :
    (occupants B w).card ≤ (∏ i, cap J i (pattern i) (restrictTo J i w)) *
      2^(Fintype.card (Rest J)) := by
  classical
  let C (i : R) := (occupants B w).image (restrictTo J i)
  let W := window (fun j : Rest J => w j.val)
  have hc (i : R) : (C i).card ≤ cap J i (pattern i) (restrictTo J i w) := by
    have hs : C i ⊆ window (restrictTo J i w) := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact Fintype.mem_piFinset.mpr fun j =>
        Fintype.mem_piFinset.mp (mem_inter.mp hv).2 j.val
    by_cases h : restrictTo J i w = pattern i
    · obtain ⟨a,ha,hm⟩ := hl w i h
      have hmissing : a ∉ C i := by
        intro hx
        obtain ⟨v,hv,he⟩ := mem_image.mp hx
        exact hm v hv he
      have ht : C i ⊆ (window (restrictTo J i w)).erase a :=
        fun x hx => mem_erase.mpr ⟨fun he => hmissing (he ▸ hx), hs hx⟩
      have ha' : a ∈ window (restrictTo J i w) := h.symm ▸ ha
      simpa [cap, h, card_erase_of_mem ha] using card_le_card ht
    · simpa [cap, h] using card_le_card hs
  have hbound : (occupants B w).card ≤ ((Fintype.piFinset C) ×ˢ W).card := by
    refine card_le_card_of_injOn (split J hd) ?_ (split J hd).injective.injOn
    intro x hx
    apply mem_product.mpr
    constructor
    · exact Fintype.mem_piFinset.mpr fun j => mem_image.mpr ⟨x,hx,rfl⟩
    · exact Fintype.mem_piFinset.mpr fun j =>
        Fintype.mem_piFinset.mp (mem_inter.mp hx).2 j.val
  rw [card_product, Fintype.card_piFinset, card_window] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (prod_le_prod (fun i _ => hc i)))

omit [Fintype I] [Fintype R] [DecidableEq R] in
theorem sum_cap (i : R) (t : Word (↥(J i))) :
    (∑ u : Word (↥(J i)), cap J i t u) = 10^(J i).card - 1 := by
  classical
  have h : (∑ u : Word (↥(J i)), cap J i t u) + 1 =
      ∑ _ : Word (↥(J i)), 2^(J i).card := by
    have hp : 0 < 2^(J i).card := by positivity
    have he : (∑ u : Word (↥(J i)), (if u = t then (1:ℕ) else 0)) = 1 := by simp
    rw [← he, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases hu : u = t <;> simp [cap, hu, Nat.sub_add_cancel (by omega : 1 ≤ (2:ℕ)^(J i).card)]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Nat.cast_id] at h
  rw [← mul_pow] at h
  change (∑ u : Word (↥(J i)), cap J i t u) + 1 = 10^(J i).card at h
  omega

/-- Natural-number form of the exact product loss. -/
theorem exact_loss (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {B : Finset (Word I)} {pattern : ∀ i, Word (↥(J i))}
    (hl : LocalLoss J B pattern) :
    B.card * 2^(Fintype.card I) ≤
      10^(Fintype.card (Rest J)) * ∏ i, (10^(J i).card - 1) := by
  classical
  rw [← sum_occupants]
  refine (sum_le_sum (fun w _ => window_cap J hd hl w)).trans_eq ?_
  rw [Fintype.sum_equiv (split J hd) _
    (fun v => (∏ i, cap J i (pattern i) (v.1 i)) * 2^(Fintype.card (Rest J)))
    (by intro w; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card]
  simp_rw [Nat.cast_id, mul_left_comm (5 ^ Fintype.card (Rest J))]
  rw [← sum_mul, ← Fintype.prod_sum]
  simp only [sum_cap]
  rw [← mul_pow, mul_comm]
  rfl


theorem coarse_loss (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {B : Finset (Word I)} {pattern : ∀ i, Word (↥(J i))} {K : ℕ}
    (hK : ∀ i, (J i).card ≤ K) (hl : LocalLoss J B pattern) :
    B.card * (10^K)^(Fintype.card R) ≤
      5^(Fintype.card I) * (10^K-1)^(Fintype.card R) := by
  classical
  let a := Fintype.card (Rest J)
  let r := Fintype.card R
  let m := Fintype.card I
  have hc : m = (∑ i, (J i).card) + a := partition_card J hd
  have hloss := exact_loss J hd hl
  have hterm (i : R) : 10^K * (10^(J i).card - 1) ≤ 10^(J i).card * (10^K-1) := by
    have hp : (10 : ℕ)^(J i).card ≤ 10^K := Nat.pow_le_pow_right (by decide) (hK i)
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one,
      Nat.mul_comm (10^K) (10^(J i).card)]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^m by positivity)
  change 2^m * (B.card * (10^K)^r) ≤ 2^m * (5^m * (10^K-1)^r)
  calc
    _ = (10^K)^r * (B.card * 2^m) := by ring
    _ ≤ (10^K)^r * (10^a * ∏ i, (10^(J i).card - 1)) :=
      Nat.mul_le_mul_left _ hloss
    _ = 10^a * ∏ i, (10^K * (10^(J i).card - 1)) := by
      rw [prod_mul_distrib, prod_const, card_univ]
      ring
    _ ≤ 10^a * ∏ i, (10^(J i).card * (10^K-1)) :=
      Nat.mul_le_mul_left _ (prod_le_prod (fun i _ => hterm i))
    _ = 10^m * (10^K-1)^r := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, hc, pow_add]
      ring
    _ = _ := by rw [show (10:ℕ) = 2*5 by decide, mul_pow, mul_assoc]

/-- Rational form, exposing the exact factor of each chosen support. -/
theorem exact_density_loss (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    {B : Finset (Word I)} {pattern : ∀ i, Word (↥(J i))}
    (hl : LocalLoss J B pattern) :
    (B.card : ℚ) / 5^(Fintype.card I) ≤
      ∏ i, (1 - (1 : ℚ) / 10^(J i).card) := by
  classical
  have h := exact_loss J hd hl
  have h' : (B.card : ℚ) * 2^(Fintype.card I) ≤
      10^(Fintype.card (Rest J)) * ∏ i, ((10 : ℚ)^(J i).card - 1) := by
    have hq := (Nat.cast_le (α := ℚ)).2 h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide : (1 : ℕ) ≤ 10)), Nat.cast_one] using hq
  have he (i : R) : (1 : ℚ) - 1 / 10^(J i).card =
      (10^(J i).card - 1) / 10^(J i).card := by
    have hn : (10 : ℚ)^(J i).card ≠ 0 := by positivity
    field_simp
  simp_rw [he]
  rw [prod_div_distrib, prod_pow_eq_pow_sum]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℚ) < 10^(Fintype.card (Rest J)) := by positivity
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  calc
    _ = (B.card : ℚ) * 10^(Fintype.card I) := by
      rw [mul_left_comm, ← pow_add, add_comm (Fintype.card (Rest J)), ← partition_card J hd]
    _ = 5^(Fintype.card I) * ((B.card : ℚ) * 2^(Fintype.card I)) := by
      rw [show (10:ℚ) = 2*5 by norm_num, mul_pow]
      ring
    _ ≤ 5^(Fintype.card I) * (10^(Fintype.card (Rest J)) *
          ∏ i, ((10 : ℚ)^(J i).card - 1)) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

end Partition


/-- Greedily select disjoint nonempty supports. The degree bound is measured
in the original family, and hence also bounds all the recursive subfamilies. -/
theorem greedy_disjoint {I R : Type*} [DecidableEq I] [DecidableEq R]
    (J : R → Finset I) (B : Finset R) (K d : ℕ)
    (hne : ∀ i ∈ B, (J i).Nonempty)
    (hK : ∀ i ∈ B, (J i).card ≤ K)
    (hd : ∀ j, (B.filter fun i => j ∈ J i).card ≤ d) :
    ∃ P ⊆ B, (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (J i) (J j)) ∧
      B.card ≤ K*d*P.card := by
  classical
  have aux (S : Finset R) (hSB : S ⊆ B) :
      ∃ P ⊆ S, (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (J i) (J j)) ∧
        S.card ≤ K*d*P.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨a,ha⟩ := hS
        let C := S.filter (fun i => ¬ Disjoint (J a) (J i))
        have hCa : a ∈ C := by
          obtain ⟨j,hj⟩ := hne a (hSB ha)
          exact mem_filter.mpr ⟨ha, fun hh => (Finset.disjoint_left.mp hh) hj hj⟩
        have hCS : C ⊆ S := filter_subset _ _
        have hcard : C.card ≤ K*d := by
          let U := (J a).biUnion fun j => B.filter (fun i => j ∈ J i)
          have hCU : C ⊆ U := by
            intro i hi
            obtain ⟨hiS,hn⟩ := mem_filter.mp hi
            have hw : ∃ j ∈ J a, j ∈ J i := by
              by_contra hw
              apply hn
              apply Finset.disjoint_left.mpr
              intro j hj hj'
              exact hw ⟨j,hj,hj'⟩
            obtain ⟨j,hja,hji⟩ := hw
            exact mem_biUnion.mpr ⟨j,hja,mem_filter.mpr ⟨hSB hiS,hji⟩⟩
          calc
            C.card ≤ U.card := card_le_card hCU
            _ ≤ ∑ j ∈ J a, (B.filter fun i => j ∈ J i).card := card_biUnion_le
            _ ≤ ∑ _ ∈ J a, d := sum_le_sum fun j _ => hd j
            _ ≤ K*d := by
              simpa using Nat.mul_le_mul_right d (hK a (hSB ha))
        have hlt : S \ C ⊂ S := sdiff_ssubset hCS ⟨a,hCa⟩
        obtain ⟨P,hP,hdis,hPcard⟩ := ih _ hlt (sdiff_subset.trans hSB)
        have haP : a ∉ P := fun h => (mem_sdiff.mp (hP h)).2 hCa
        have hcross (i : R) (hi : i ∈ P) : Disjoint (J a) (J i) := by
          obtain ⟨hiS,hiC⟩ := mem_sdiff.mp (hP hi)
          by_contra hn
          exact hiC (mem_filter.mpr ⟨hiS,hn⟩)
        refine ⟨insert a P, insert_subset ha (hP.trans sdiff_subset), ?_, ?_⟩
        · intro i hi j hj hn
          by_cases hi' : i = a
          · subst i
            exact hcross j ((mem_insert.mp hj).resolve_left (Ne.symm hn))
          · have hiP := (mem_insert.mp hi).resolve_left hi'
            by_cases hj' : j = a
            · subst j
              exact (hcross i hiP).symm
            · exact hdis i hiP j ((mem_insert.mp hj).resolve_left hj') hn
        · rw [card_insert_of_notMem haP, Nat.mul_add, Nat.mul_one,
            ← card_sdiff_add_card_eq_card hCS]
          exact Nat.add_le_add hPcard hcard
      · have he := not_nonempty_iff_eq_empty.mp hS
        subst S
        exact ⟨∅, by simp, by simp, by simp⟩
  exact aux B Subset.rfl

end SparseInverseCount
