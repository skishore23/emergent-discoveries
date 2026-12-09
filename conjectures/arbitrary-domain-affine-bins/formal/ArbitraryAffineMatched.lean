import ArbitraryAffineOneLetter
import ArbitraryAffineWindowCount

open scoped BigOperators

namespace ArbitraryAffine

variable {p q n : ℕ} [NeZero p]

noncomputable def matchedPosition {D : Finset (Word p n)} (e : Fin n → ZMod p ≃ ZMod p)
    (offset : Domain D → Fin n → ℝ) (x : Domain D) (i : Fin n) : ℝ :=
  ((e i (x.val i)).val : ℝ) / p + offset x i

def MatchedPreserves {D : Finset (Word p n)} (e : Fin n → ZMod p ≃ ZMod p)
    (q : ℕ) (offset : Domain D → Fin n → ℝ) : Prop :=
  (∀ x i, 0 ≤ offset x i ∧ offset x i < 1 / (p : ℝ)) ∧
  ∀ x y : Domain D, NativeDistinguishable q x.val y.val →
    ∃ i, Separated p q (matchedPosition e offset x i) (matchedPosition e offset y i)

private noncomputable def records (D : Finset (Word p n)) (e : Fin n → ZMod p ≃ ZMod p)
    (q : ℕ) (P : Finset (Fin n)) : Finset (Word p n) := by
  classical
  exact Finset.univ.filter (fun a => ∃ x ∈ D, ∀ j,
    if j ∈ P then InWindow q (a j) (e j (x j)) else a j = x j)

private theorem mem_records {D : Finset (Word p n)} {e : Fin n → ZMod p ≃ ZMod p}
    {P : Finset (Fin n)} {a : Word p n} :
    a ∈ records D e q P ↔ ∃ x ∈ D, ∀ j,
      if j ∈ P then InWindow q (a j) (e j (x j)) else a j = x j := by
  classical
  simp [records]

private noncomputable def fiber (F : Finset (Word p n)) (i : Fin n) (a : Word p n) :
    Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun x => Function.update a i x ∈ F)

private theorem mem_fiber {F : Finset (Word p n)} {i : Fin n} {a : Word p n}
    {x : ZMod p} : x ∈ fiber F i a ↔ Function.update a i x ∈ F := by
  classical
  simp [fiber]

private noncomputable def erased (p n : ℕ) [NeZero p] (i : Fin n) : Finset (Word p n) := by
  classical
  exact Finset.univ.filter (fun a => a i = 0)

private theorem card_eq_sum_fibers (F : Finset (Word p n)) (i : Fin n) :
    F.card = ∑ a ∈ erased p n i, (fiber F i a).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := erased p n i)
    (f := fun a => Function.update a i 0) (by intro a _; simp [erased])]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a i = 0 := (Finset.mem_filter.mp ha).2
  let f (x : ZMod p) := Function.update a i x
  have he : F.filter (fun b => Function.update b i 0 = a) = (fiber F i a).image f := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image, mem_fiber]
    constructor
    · rintro ⟨hb, he⟩
      have hh : f (b i) = b := by
        change Function.update a i (b i) = b
        rw [← he, Function.update_idem, Function.update_eq_self]
      exact ⟨b i, by simpa only [← show f (b i) = Function.update a i (b i) from rfl, hh] using hb, hh⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, by simpa [f] using ha'.symm⟩
  rw [he, Finset.card_image_of_injective]
  intro x y hh
  simpa [f] using congrFun hh i

private noncomputable def starts (q : ℕ) (B : Finset (ZMod p)) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun s => ∃ a ∈ B, InWindow q s a)

private theorem starts_grow (hq : 2 ≤ q) (hpq : 2 * q < p) (B : Finset (ZMod p))
    (hB : B.card < p) :
    p * B.card ≤ (p - 1) * (starts q B).card := by
  classical
  have hpin : p - 1 + 1 = p := by omega
  by_cases hn : B.Nonempty
  · have hin (s : ZMod p) (hs : s ∈ B) : s ∈ starts q B := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, by
        have hq' : 0 < q := by omega
        simpa [InWindow] using hq'⟩
    have hin' (s : ZMod p) (hs : s ∈ B) : s - 1 ∈ starts q B := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, by
        have hval : (1 : ZMod p).val = 1 :=
          by simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n := p) (show 1 < p by omega)
        rw [InWindow, show s - (s - 1) = 1 by abel, hval]
        omega⟩
    have hlt : B.card < (starts q B).card := by
      by_contra! hle
      have heq := Finset.eq_of_subset_of_card_le hin hle
      obtain ⟨b, hb⟩ := hn
      have hreach (k : ℕ) : b - (k : ZMod p) ∈ B := by
        induction k with
        | zero => simpa
        | succ k ih =>
          have hh := hin' _ ih
          rw [← heq] at hh
          rw [Nat.cast_succ, sub_add_eq_sub_sub]
          exact hh
      have hall : B = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        simpa only [ZMod.natCast_zmod_val, sub_sub_cancel] using hreach (b - x).val
      rw [hall, Finset.card_univ, ZMod.card] at hB
      omega
    have hc : B.card ≤ p - 1 := by omega
    calc
      p * B.card = (p - 1) * B.card + B.card := by
        calc
          p * B.card = (p - 1 + 1) * B.card := congrArg (· * B.card) hpin.symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (p - 1) * B.card + (p - 1) := Nat.add_le_add_left hc _
      _ = (p - 1) * (B.card + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ hlt
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

private theorem fiber_proper {D : Finset (Word p n)} {e : Fin n → ZMod p ≃ ZMod p}
    {offset : Domain D → Fin n → ℝ} (hq : 2 ≤ q) (hpq : 2 * q < p)
    (h : MatchedPreserves e q offset) (P : Finset (Fin n)) {i : Fin n} (hi : i ∉ P)
    (a : Word p n) :
    (fiber (records D e q P) i a).card < p := by
  classical
  by_contra! hn
  have hall : fiber (records D e q P) i a = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [ZMod.card] using hn
  have hex (x : ZMod p) := mem_records.mp (mem_fiber.mp
    (show x ∈ fiber (records D e q P) i a by rw [hall]; exact Finset.mem_univ _))
  choose w hw hrec using hex
  let X (x : ZMod p) : Domain D := ⟨w x, hw x⟩
  let f (x : ZMod p) := matchedPosition e offset (X x) i
  have hiword (x : ZMod p) : w x i = x := by
    have hz : x = w x i := by simpa [hi] using hrec x i
    exact hz.symm
  apply no_oneLetter_chart (show 1 ≤ q by omega) hpq f
  · intro x
    exact bin_position_bounds _ (h.1 (X x) i)
  intro x y hxy
  have hd : NativeDistinguishable q (X x).val (X y).val :=
    ⟨i, by change q ≤ cyclicDistance (w y i - w x i); rw [hiword, hiword]; exact hxy⟩
  obtain ⟨j, hj⟩ := h.2 (X x) (X y) hd
  by_cases he : j = i
  · subst j
    exact hj
  · by_cases hP : j ∈ P
    · have hxj : InWindow q (a j) (e j (w x j)) := by
        simpa [hP, Function.update_of_ne he] using hrec x j
      have hyj : InWindow q (a j) (e j (w y j)) := by
        simpa [hP, Function.update_of_ne he] using hrec y j
      exact (window_not_separated hxj hyj (h.1 (X x) j) (h.1 (X y) j) hj).elim
    · have hxj : a j = w x j := by simpa [hP, Function.update_of_ne he] using hrec x j
      have hyj : a j = w y j := by simpa [hP, Function.update_of_ne he] using hrec y j
      have hdist := separated_requires_bin_distance (show 1 ≤ q by omega)
        (h.1 (X x) j) (h.1 (X y) j) hj
      change q ≤ cyclicDistance (e j (w y j) - e j (w x j)) at hdist
      rw [← hxj, ← hyj, sub_self] at hdist
      simp [cyclicDistance] at hdist
      omega

private theorem expand_records {D : Finset (Word p n)} {e : Fin n → ZMod p ≃ ZMod p}
    {offset : Domain D → Fin n → ℝ} (hq : 2 ≤ q) (hpq : 2 * q < p)
    (h : MatchedPreserves e q offset) (P : Finset (Fin n)) {i : Fin n} (hi : i ∉ P) :
    p * (records D e q P).card ≤ (p - 1) * (records D e q (insert i P)).card := by
  classical
  rw [card_eq_sum_fibers _ i, card_eq_sum_fibers _ i, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let B := (fiber (records D e q P) i a).image (e i)
  have hcard : B.card = (fiber (records D e q P) i a).card :=
    Finset.card_image_of_injective _ (e i).injective
  have hc : B.card < p := hcard ▸ fiber_proper hq hpq h P hi a
  have hsub : starts q B ⊆ fiber (records D e q (insert i P)) i a := by
    intro s hs
    obtain ⟨b, hb, hwin⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w, hw, hw'⟩ := mem_records.mp (mem_fiber.mp hc)
    have he : w i = c := by
      have hz : c = w i := by simpa [hi] using hw' i
      exact hz.symm
    apply mem_fiber.mpr
    apply mem_records.mpr
    refine ⟨w, hw, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa [he] using hwin
    · simpa [Finset.mem_insert, hj, Function.update_of_ne hj] using hw' j
  rw [← hcard]
  exact (starts_grow hq hpq B hc).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

/-- Exact matched density for arbitrary retained words and whole-word offsets. -/
theorem matched_card {D : Finset (Word p n)} {e : Fin n → ZMod p ≃ ZMod p}
    {offset : Domain D → Fin n → ℝ} (hq : 2 ≤ q) (hpq : 2 * q < p)
    (h : MatchedPreserves e q offset) : D.card ≤ (p - 1) ^ n := by
  classical
  have hbase : records D e q ∅ = D := by
    ext x
    rw [mem_records]
    simp only [Finset.notMem_empty, ite_false]
    constructor
    · rintro ⟨w, hw, he⟩
      rwa [funext he]
    · exact fun hx => ⟨x, hx, fun _ => rfl⟩
  have hg (P : Finset (Fin n)) :
      D.card * p ^ P.card ≤ (records D e q P).card * (p - 1) ^ P.card := by
    induction P using Finset.induction_on with
    | empty => simp [hbase]
    | @insert i P hi ih =>
      have hstep := expand_records hq hpq h P hi
      rw [Finset.card_insert_of_notMem hi, pow_succ, pow_succ, ← Nat.mul_assoc]
      calc
        _ ≤ ((records D e q P).card * (p - 1) ^ P.card) * p :=
          Nat.mul_le_mul_right _ ih
        _ = (p * (records D e q P).card) * (p - 1) ^ P.card := by ac_rfl
        _ ≤ ((p - 1) * (records D e q (insert i P)).card) * (p - 1) ^ P.card :=
          Nat.mul_le_mul_right _ hstep
        _ = _ := by ac_rfl
  have htotal := hg Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at htotal
  have hr : (records D e q Finset.univ).card ≤ p ^ n := by
    simpa [Word, ZMod.card] using Finset.card_le_univ (records D e q Finset.univ)
  have hf : D.card * p ^ n ≤ (p - 1) ^ n * p ^ n :=
    htotal.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right ((p - 1) ^ n) hr)
  exact Nat.le_of_mul_le_mul_right hf (Nat.pow_pos (NeZero.pos p))

end ArbitraryAffine
