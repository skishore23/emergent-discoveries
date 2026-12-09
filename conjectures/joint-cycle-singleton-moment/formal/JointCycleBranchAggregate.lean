import JointCycleGoodAggregate
import JointCycleMixedCount
import Mathlib.Algebra.Order.Chebyshev

open Finset
open scoped Classical

namespace JointCycle

/-- If each one-coordinate slice has at most k witnesses, the entire event
is bounded by k times the number of settings of the other coordinates. -/
theorem coordinate_slice_card {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (i : I) (P : (I → A) → Prop) [DecidablePred P] (k : ℕ)
    (h : ∀ y, (univ.filter fun x => P (Function.update y i x)).card ≤ k) :
    (univ.filter P).card ≤ Fintype.card A ^ (Fintype.card I - 1) * k := by
  classical
  let e := Equiv.funSplitAt i A
  let F (y : I → A) (j : {j : I // j ≠ i}) := y j.val
  rw [card_eq_sum_card_fiberwise (f := F) (t := univ) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : {j : I // j ≠ i} → A, k := by
      apply sum_le_sum
      intro w _
      by_cases hw : ∃ y, F y = w
      · obtain ⟨y, rfl⟩ := hw
        have hi : ((univ.filter P).filter (fun x => F x = F y)).card ≤
            (univ.filter fun x => P (Function.update y i x)).card := by
          apply card_le_card_of_injOn (fun x : I → A => x i)
          · intro x hx
            have hx' := (mem_filter.mp hx).2
            have he : Function.update y i (x i) = x := by
              funext j
              by_cases hj : j = i
              · subst j
                simp
              · rw [Function.update_of_ne hj]
                exact (congrFun hx' ⟨j, hj⟩).symm
            exact mem_filter.mpr ⟨mem_univ _, he.symm ▸ (mem_filter.mp (mem_filter.mp hx).1).2⟩
          · intro x hx z hz h0
            apply e.injective
            exact Prod.ext h0 ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
        exact hi.trans (h y)
      · have he : ((univ.filter P).filter (fun x => F x = w)) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx => hw ⟨x, (mem_filter.mp hx).2⟩
        simp [he]
    _ = _ := by
      have hI : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
        rw [Fintype.card_subtype_compl (fun j : I => j = i)]
        simp
      simp [hI]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {t : ℕ} [Fact t.Prime]

noncomputable def branchFiber {l : ℕ} (G : Fin l → Prop)
    (z : Fin l → Alphabet K × Alphabet K) : ℕ :=
  Nat.card (Branch (t := t) G z)

theorem branchFiber_eq_partFiber {l : ℕ} (G : Fin l → Prop)
    (z : Fin l → Alphabet K × Alphabet K) :
    branchFiber (t := t) G z =
      (partFiber (localTable t) (fun p => ∀ i, Good t (p.1 i) ↔ G i) z).card := by
  unfold branchFiber
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨p.val, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, p.property.1⟩, p.property.2⟩⟩
      invFun := fun p => ⟨p.val, (mem_filter.mp (mem_filter.mp p.property).1).2,
        (mem_filter.mp p.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def returnSlopeOne {l : ℕ} (G : Fin (l + 1) → Prop)
    (z : Fin (l + 1) → Alphabet K × Alphabet K) : Prop :=
  (prefixCoeffs (periodic (rightSlope (t := t) G z))
    (periodic (rightShift (t := t) G z)) (l + 1)).1 = 1

theorem sum_branchFiber_on {l : ℕ} (G : Fin l → Prop)
    (E : Finset (Fin l → Alphabet K × Alphabet K)) :
    ∑ z ∈ E, branchFiber (t := t) G z =
      (univ.filter (fun p : Assignment (Alphabet K) l =>
        (∀ i, Good t (p.1 i) ↔ G i) ∧ output (localTable t) p ∈ E)).card := by
  rw [card_eq_sum_card_fiberwise (f := output (localTable t)) (t := E)
    (fun _ hx => (mem_filter.mp hx).2.2)]
  apply sum_congr rfl
  intro z hz
  rw [branchFiber_eq_partFiber]
  congr 1
  ext x
  simp only [partFiber, fiber, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨⟨h, hz⟩, rfl⟩
  · exact fun h => ⟨h.2, h.1.1⟩

/-- A one-coordinate counting estimate bounds a restricted branch mass. -/
theorem branch_event_mass [CharP K t] {l : ℕ} (hK : Fintype.card K = t ^ 3)
    (G : Fin (l + 1) → Prop) (i : Fin (l + 1))
    (E : Finset (Fin (l+1) → Alphabet K × Alphabet K))
    (hE : ∀ a, (∀ j, Good t (a j) ↔ G j) → ∀ y,
      (univ.filter fun x => output (localTable t) (a,Function.update y i x) ∈ E).card ≤ t) :
    let N := t ^ 3 - 1
    let B := N / (t - 1)
    let b := (univ.filter fun i => ¬ G i).card
    (∑ z ∈ E, branchFiber (t := t) G z) ≤
      ((N - B) ^ (l + 1 - b) * B ^ b) * (N ^ l * t) := by
  dsimp only
  let X := (univ : Finset (Fin (l + 1) → Alphabet K)).filter
    (fun a => ∀ j, Good t (a j) ↔ G j)
  let Y (a : Fin (l + 1) → Alphabet K) :=
    (univ : Finset (Fin (l + 1) → Alphabet K)).filter
      (fun y => output (localTable t) (a,y) ∈ E)
  have hY (a) (ha : a ∈ X) : (Y a).card ≤ (t ^ 3 - 1) ^ l * t := by
    have h := coordinate_slice_card i (fun y => output (localTable t) (a,y) ∈ E) t
      (hE a (mem_filter.mp ha).2)
    have hA : Fintype.card (Alphabet K) = t ^ 3 - 1 := by
      rw [← Nat.card_eq_fintype_card, card_alphabet, hK]
    simpa [Y, hA] using h
  have hX : X.card = (t ^ 3 - 1 - (t ^ 3 - 1) / (t - 1)) ^
        (l + 1 - (univ.filter fun i => ¬ G i).card) *
      ((t ^ 3 - 1) / (t - 1)) ^ (univ.filter fun i => ¬ G i).card := by
    have e : BranchInput (K := K) (t := t) G ≃ ↥X × (Fin (l + 1) → Alphabet K) :=
      { toFun := fun p => (⟨p.val.1, mem_filter.mpr ⟨mem_univ _, p.property⟩⟩, p.val.2)
        invFun := fun p => ⟨(p.1.val, p.2), (mem_filter.mp p.1.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := branchInput_card (K := K) (t := t) G hK
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := ↥X), Fintype.card_coe,
      Nat.card_pi] at he
    simp only [card_alphabet, hK, prod_const, card_univ, Fintype.card_fin] at he
    have ht := (Fact.out : Nat.Prime t).one_lt
    have hN : 0 < t ^ 3 - 1 := by
      have ht := (Fact.out : Nat.Prime t).two_le
      have h := Nat.pow_le_pow_left ht 3
      omega
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hN _) he
  rw [sum_branchFiber_on]
  rw [card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := X) (fun _ hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩)]
  calc
    _ ≤ ∑ _ ∈ X, (t ^ 3 - 1) ^ l * t := by
      apply sum_le_sum
      intro a ha
      have he : (((univ.filter (fun p : Assignment (Alphabet K) (l + 1) =>
          (∀ i, Good t (p.1 i) ↔ G i) ∧ output (localTable t) p ∈ E)).filter
            (fun p => p.1 = a)).card) ≤ (Y a).card := by
        apply card_le_card_of_injOn Prod.snd
        · intro p hp
          have h := (mem_filter.mp hp).2
          have hh := (mem_filter.mp (mem_filter.mp hp).1).2.2
          exact mem_filter.mpr ⟨mem_univ _, by simpa [← h] using hh⟩
        · intro p hp q hq he
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      exact he.trans (hY a ha)
    _ = _ := by simp [hX]

/-- The unit-multiplier subfamily of a mixed branch loses one right-label
degree of freedom, up to the polynomial root bound t. -/
theorem mixed_slope_mass [CharP K t] {l : ℕ} (hK : Fintype.card K = t ^ 3)
    (G : Fin (l + 1) → Prop) (i : Fin (l + 1))
    (hm : (G i ∧ ¬ G (next i)) ∨ (¬ G i ∧ G (next i))) :
    let N := t ^ 3 - 1
    let B := N / (t - 1)
    let b := (univ.filter fun i => ¬ G i).card
    (∑ z ∈ univ.filter (returnSlopeOne (K := K) (t := t) G), branchFiber (t := t) G z) ≤
      ((N - B) ^ (l + 1 - b) * B ^ b) * (N ^ l * t) := by
  apply branch_event_mass hK G i
  intro a ha y
  have hh := mixed_return_slope_card (a,y) G ha i hm
  convert hh using 1
  congr 1
  ext x
  simp [returnSlopeOne]


theorem mixed_vertex_exists {l : ℕ} (G : Fin (l + 1) → Prop)
    (hg : ∃ i, G i) (hb : ∃ i, ¬ G i) :
    ∃ i, (G i ∧ ¬ G (next i)) ∨ (¬ G i ∧ G (next i)) := by
  classical
  by_contra h
  have he (i : Fin (l + 1)) : G i ↔ G (next i) := by
    by_cases hi : G i <;> by_cases hj : G (next i)
    · simp [hi,hj]
    · exact (h ⟨i, Or.inl ⟨hi,hj⟩⟩).elim
    · exact (h ⟨i, Or.inr ⟨hi,hj⟩⟩).elim
    · simp [hi,hj]
  have hG (i : Fin (l + 1)) : G i ↔ G 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hh : next i.castSucc = i.succ :=
        Fin.ext (next_of_lt i.castSucc (Nat.succ_lt_succ i.isLt))
      exact (hh ▸ he i.castSucc).symm.trans ih
  obtain ⟨i, hi⟩ := hg
  obtain ⟨j, hj⟩ := hb
  exact hj ((hG j).mpr ((hG i).mp hi))

theorem bad_branch_squared_bound [CharP K t] {l : ℕ} (hl : 2 ≤ l)
    (hK : Fintype.card K = t ^ 3) (G : Fin (l + 1) → Prop)
    (hbad : ∃ j, ¬ G j) :
    t * (∑ z : Fin (l + 1) → Alphabet K × Alphabet K, branchFiber (t := t) G z ^ 2) ≤
      (6 + 2^(l+2)) * (t^3-1)^(2*(l+1)) := by
  let N := t^3-1
  let B := N/(t-1)
  let n := l+1
  let M := N^(2*n)
  let b := (univ.filter fun i => ¬ G i).card
  let c (z : Fin (l+1) → Alphabet K × Alphabet K) := branchFiber (t := t) G z
  have ht := (Fact.out : t.Prime).two_le
  have htN : t ≤ N := by
    dsimp [N]
    have : t+1 ≤ t^3 := by nlinarith [Nat.mul_le_mul_left (t*t) ht]
    omega
  have hN : 1 ≤ N := by omega
  have hB : B ≤ N := Nat.div_le_self ..
  have hBes : B*(t-1)=N := Nat.div_mul_cancel (by
    dsimp [N]; simpa using Nat.pow_sub_one_dvd_pow_sub_one t (show 1 ∣ 3 by decide))
  have htB : t*B≤2*N := by
    calc
      _ ≤ (2*(t-1))*B := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [mul_assoc, mul_comm (t-1) B, hBes]
  have hb : 1 ≤ b := by
    obtain ⟨j,hj⟩ := hbad
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hbn : b ≤ n := by simpa [n] using card_le_univ (s := univ.filter fun i => ¬ G i)
  have hcap (z) : c z ≤ B := by
    obtain ⟨j,hj⟩ := hbad
    have h := branch_card_le_badRows (t := t) G z j hj
    rwa [card_badRows hK] at h
  let E := univ.filter (returnSlopeOne (K := K) (t := t) G)
  have hmass : ∑ z, c z = (N-B)^(n-b)*B^b*N^n := by
    have h := sum_branchFiber_on (t := t) G (univ : Finset (Fin (l+1) → Alphabet K × Alphabet K))
    simp only [mem_univ, and_true] at h
    have he := branchInput_card (K := K) (t := t) G hK
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at he
    exact h.trans he
  have hM : M = N^n*N^n := by dsimp [M]; rw [two_mul,pow_add]
  change t*(∑ z, c z ^ 2) ≤ (6+2^(l+2))*M
  by_cases hg : ∃ i, G i
  · obtain ⟨i,hi⟩ := mixed_vertex_exists G hg hbad
    have hE := mixed_slope_mass hK G i hi
    change (∑ z ∈ E, c z) ≤ ((N-B)^(n-b)*B^b)*(N^l*t) at hE
    have hleft : (N-B)^(n-b)*B^b ≤ B*N^l := by
      have hpow : B^b = B*B^(b-1) := by rw [←pow_succ', Nat.sub_add_cancel hb]
      rw [hpow, ←mul_assoc, mul_comm ((N-B)^(n-b)) B, mul_assoc]
      apply Nat.mul_le_mul_left
      have he : n-b+(b-1)=l := by dsimp [n] at *; omega
      rw [← he, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le ..) _) (Nat.pow_le_pow_left hB _)
    have hsq : ∑ z, c z^2 ≤ (∑ z,c z)+B*(∑ z ∈ E,c z) := by
      rw [mul_sum]
      change _ ≤ _ + ∑ z ∈ univ.filter (returnSlopeOne (K := K) (t := t) G), B * c z
      rw [sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro z _
      by_cases hz : returnSlopeOne (K := K) (t := t) G z
      · rw [ite_eq_left hz, pow_two]
        exact (Nat.mul_le_mul_right _ (hcap z)).trans (Nat.le_add_left ..)
      · rw [ite_eq_right hz, add_zero, pow_two]
        have hc : c z ≤ 1 := branch_card_le_one_of_return_slope_ne_one G z hz
        exact (Nat.mul_le_mul_right _ hc).trans_eq (one_mul _)
    have hmain : t*((N-B)^(n-b)*B^b*N^n) ≤ 2*M := by
      calc
        _ ≤ t*(B*N^l*N^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hleft)
        _ = (t*B)*(N^l*N^n) := by ring
        _ ≤ (2*N)*(N^l*N^n) := Nat.mul_le_mul_right _ htB
        _ = 2*M := by rw [hM, mul_assoc, ← mul_assoc N, ← pow_succ']
    have hsecond : t*(B*(((N-B)^(n-b)*B^b)*(N^l*t))) ≤ 4*M := by
      calc
        _ ≤ t*(B*((B*N^l)*(N^l*t))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hleft))
        _ = (t*B)*(t*B)*(N^l*N^l) := by ring
        _ ≤ (2*N)*(2*N)*(N^l*N^l) := Nat.mul_le_mul_right _ (Nat.mul_le_mul htB htB)
        _ = 4*M := by
          rw [hM]
          change _ = 4*(N^(l+1)*N^(l+1))
          simp only [pow_succ']
          ring
    have hh := Nat.mul_le_mul_left t hsq
    rw [mul_add, hmass] at hh
    have hp := Nat.mul_le_mul_left t (Nat.mul_le_mul_left B hE)
    exact hh.trans ((Nat.add_le_add hmain (hp.trans hsecond)).trans (by ring_nf; omega))
  · have hb' : b = n := by
      have he : (univ.filter fun i => ¬ G i) = (univ : Finset (Fin (l+1))) :=
        filter_eq_self.mpr fun i _ hi => hg ⟨i,hi⟩
      simp [b,he,n]
    have hs : ∑ z,c z^2 ≤ B*(∑ z,c z) := by
      rw [mul_sum]
      exact sum_le_sum fun z _ => by rw [pow_two]; exact Nat.mul_le_mul_right _ (hcap z)
    have he : t*B^4 ≤ 16*N^3 := by
      have h := Nat.pow_le_pow_left htB 4
      rw [mul_pow,mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<t^3)
      calc
        _ = t^4*B^4 := by ring
        _ ≤ 2^4*N^4 := h
        _ = 16*N^3*N := by ring
        _ ≤ 16*N^3*t^3 := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ = _ := by ring
    have hm' : t*(B*(B^n*N^n)) ≤ 16*M := by
      calc
        _ = (t*B^4)*(B^(n-3)*N^n) := by
          calc
            _ = t*(B*B^n)*N^n := by ring
            _ = _ := by
              rw [← pow_succ', show n+1=4+(n-3) by dsimp [n]; omega, pow_add]
              ring
        _ ≤ (16*N^3)*(N^(n-3)*N^n) := Nat.mul_le_mul he (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB _))
        _ = 16*M := by rw [hM, mul_assoc, ←mul_assoc (N^3), ←pow_add, show 3+(n-3)=n by dsimp [n]; omega]
    have hu := Nat.mul_le_mul_left t hs
    rw [hmass, hb', Nat.sub_self, pow_zero, one_mul] at hu
    have hconst : 16 ≤ 6+2^(l+2) := by
      have := Nat.pow_le_pow_right (by decide : 1≤2) (show 4≤l+2 by omega)
      omega
    exact hu.trans (hm'.trans (Nat.mul_le_mul_right _ hconst))


/-- The bad fiber is the disjoint sum over Boolean masks other than all-good. -/
theorem badFiber_eq_sum_masks {l : ℕ} (z : Fin l → Alphabet K × Alphabet K) :
    badFiber (t := t) z =
      ∑ m ∈ (univ : Finset (Fin l → Bool)).erase (fun _ => true),
        branchFiber (t := t) (fun i => m i = true) z := by
  let mask (p : Assignment (Alphabet K) l) (i : Fin l) : Bool := decide (Good t (p.1 i))
  unfold badFiber
  rw [card_eq_sum_card_fiberwise (f := mask) (t := univ.erase (fun _ => true)) (fun p hp => by
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro he
    exact (mem_filter.mp hp).2 (fun i => of_decide_eq_true (congrFun he i)))]
  apply sum_congr rfl
  intro m hm
  rw [branchFiber_eq_partFiber]
  congr 1
  ext p
  simp only [mem_filter, partFiber]
  have he : mask p = m ↔ ∀ i, Good t (p.1 i) ↔ m i = true := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    change decide (Good t (p.1 i)) = m i ↔ _
    cases m i <;> simp
  rw [he]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hz, hp⟩
    refine ⟨⟨hz, ?_⟩, hp⟩
    intro ha
    apply (mem_erase.mp hm).1
    funext i
    exact (hp i).mp (ha i)

/-- Pointwise Cauchy–Schwarz and the single-branch bounds control the
entire bad squared norm at the native scale. -/
theorem bad_squared_bound [CharP K t] {l : ℕ} (hl : 2 ≤ l) (hK : Fintype.card K = t ^ 3) :
    t * (∑ z : Fin (l+1) → Alphabet K × Alphabet K, badFiber (t := t) z ^ 2) ≤
      ((2^(l+1))^2 * (6+2^(l+2))) * (t^3-1)^(2*(l+1)) := by
  let S := (univ : Finset (Fin (l+1) → Bool)).erase (fun _ => true)
  let c (m : Fin (l+1) → Bool) (z : Fin (l+1) → Alphabet K × Alphabet K) :=
    branchFiber (t := t) (fun i => m i = true) z
  let M := (t^3-1)^(2*(l+1))
  let C := 6+2^(l+2)
  let L := 2^(l+1)
  have hS : S.card ≤ L := by simpa [L] using card_le_univ (s := S)
  have hm (m : Fin (l+1) → Bool) (hm : m ∈ S) : t*(∑ z,c m z^2) ≤ C*M := by
    apply bad_branch_squared_bound hl hK
    by_contra h
    push Not at h
    exact (mem_erase.mp hm).1 (funext h)
  have hcs (z : Fin (l+1) → Alphabet K × Alphabet K) :
      badFiber (t := t) z ^ 2 ≤ L * ∑ m ∈ S, c m z ^ 2 := by
    rw [badFiber_eq_sum_masks]
    change (∑ m ∈ S, c m z)^2 ≤ _
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun m => c m z)
    exact h.trans (Nat.mul_le_mul_right _ hS)
  change t * (∑ z, badFiber (t := t) z ^ 2) ≤ L^2*C*M
  calc
    _ ≤ t*(∑ z, L * ∑ m ∈ S,c m z^2) := Nat.mul_le_mul_left _ (sum_le_sum fun z _ => hcs z)
    _ = L * ∑ m ∈ S, t * ∑ z,c m z^2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun z _ => by ring
    _ ≤ L * ∑ _ ∈ S, C*M := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ L*(L*(C*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS)
        _ = _ := by ring

end JointCycle
