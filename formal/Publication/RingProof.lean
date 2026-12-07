import Publication.RingSpec
import Publication.RingReturn
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RingSpec

theorem legalReplay_protected {n : Nat} {I : Instance n} {moves : List (Swap n)}
    (legal : Legal I moves) {x : Station n} (pin : I.editable x = false) :
    replay I moves x = I.original.toFun x := by
  unfold replay
  have preserve : ∀ (steps : List (Swap n)) (f : Station n → Station n),
      Legal I steps →
      (steps.foldl (fun successor swap y => successor (exchange swap y)) f) x = f x := by
    intro steps
    induction steps with
    | nil => simp
    | cons s tail ih =>
      intro f h
      have hs := h s (by simp)
      have hl : x ≠ s.1 := by
        intro eq
        rw [← eq, pin] at hs
        simp at hs
      have hr : x ≠ s.2 := by
        intro eq
        rw [← eq, pin] at hs
        simp at hs
      change (tail.foldl (fun successor swap y => successor (exchange swap y))
        (fun y => f (exchange s y))) x = f x
      rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
      simp [exchange, hl, hr]
  exact preserve moves _ legal

theorem target_successor_ring {n : Nat} {I : Instance n} {p : Perm n}
    (target : Target I p) (x : Station n) : I.ring x = I.ring (p.toFun x) :=
  (target x (p.toFun x)).mp ⟨1, rfl⟩

theorem repair_boundary_changed {n : Nat} {I : Instance n}
    {moves : List (Swap n)} {p : Perm n} (repair : Repair I moves p)
    {x : Station n} (boundary : Boundary I x) : p.toFun x ≠ I.original.toFun x := by
  intro eq
  exact boundary (eq ▸ target_successor_ring repair.2.2.2 x)

theorem repair_boundary_editable {n : Nat} {I : Instance n}
    {moves : List (Swap n)} {p : Perm n} (repair : Repair I moves p)
    {x : Station n} (boundary : Boundary I x) : I.editable x = true := by
  cases pin : I.editable x with
  | false => exact (repair_boundary_changed repair boundary (repair.2.2.1 x pin)).elim
  | true => rfl

theorem repair_cycle_escape {n : Nat} {I : Instance n}
    {moves : List (Swap n)} {p : Perm n} (repair : Repair I moves p)
    {x z : Station n} (sameRing : I.ring x = I.ring z)
    (outside : ¬ SameOrbit I.original x z) :
    ∃ y, SameOrbit I.original x y ∧ p.toFun y ≠ I.original.toFun y := by
  classical
  apply Classical.byContradiction
  intro h
  have fixed (y : Station n) (orbit : SameOrbit I.original x y) :
      p.toFun y = I.original.toFun y := by
    apply Classical.byContradiction
    intro changed
    exact h ⟨y, orbit, changed⟩
  have identical (k : Nat) : stepPower p.toFun k x = stepPower I.original.toFun k x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change p.toFun (stepPower p.toFun k x) = I.original.toFun (stepPower I.original.toFun k x)
      rw [ih, fixed _ ⟨k, rfl⟩]
  obtain ⟨k, hk⟩ := (repair.2.2.2 x z).mpr sameRing
  exact outside ⟨k, (identical k).symm.trans hk⟩

theorem repair_cycle_editable {n : Nat} {I : Instance n}
    {moves : List (Swap n)} {p : Perm n} (repair : Repair I moves p)
    {x z : Station n} (sameRing : I.ring x = I.ring z)
    (outside : ¬ SameOrbit I.original x z) : CycleEditable I x := by
  obtain ⟨y, hy, changed⟩ := repair_cycle_escape repair sameRing outside
  refine ⟨y, hy, ?_⟩
  cases pin : I.editable y with
  | false => exact (changed (repair.2.2.1 y pin)).elim
  | true => rfl

private def toEquiv {n : Nat} (p : Perm n) : Equiv.Perm (Station n) :=
  ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

private def swapEquiv {n : Nat} (s : Swap n) : Equiv.Perm (Station n) :=
  Equiv.swap s.1 s.2

private theorem swapEquiv_apply {n : Nat} (s : Swap n) (x : Station n) :
    swapEquiv s x = exchange s x := by
  simp [swapEquiv, Equiv.swap_apply_def, exchange]

private theorem fold_swaps_product {n : Nat} (moves : List (Swap n))
    (p : Equiv.Perm (Station n)) (x : Station n) :
    (moves.foldl (fun successor swap y => successor (exchange swap y)) (⇑p)) x =
      (p * (moves.map swapEquiv).prod) x := by
  induction moves generalizing p with
  | nil => simp
  | cons s tail ih =>
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    have eq : (fun y => p (exchange s y)) = ⇑(p * swapEquiv s) := by
      funext y
      rw [Equiv.Perm.mul_apply, swapEquiv_apply]
    rw [eq, ih]

private theorem replay_product {n : Nat} (I : Instance n) (moves : List (Swap n)) (x : Station n) :
    replay I moves x = (toEquiv I.original * (moves.map swapEquiv).prod) x :=
  fold_swaps_product moves (toEquiv I.original) x

private theorem factored_on_support {n : Nat} (p : Equiv.Perm (Station n)) :
    ∃ moves : List (Swap n), (moves.map swapEquiv).prod = p ∧
      ∀ s ∈ moves, s.1 ≠ s.2 ∧ p s.1 ≠ s.1 ∧ p s.2 ≠ s.2 := by
  have factor (remaining : List (Station n)) (q : Equiv.Perm (Station n))
      (covers : ∀ x, q x ≠ x → x ∈ remaining) :
      ∃ moves : List (Swap n), (moves.map swapEquiv).prod = q ∧
        ∀ s ∈ moves, s.1 ≠ s.2 ∧ q s.1 ≠ s.1 ∧ q s.2 ≠ s.2 := by
    induction remaining generalizing q with
    | nil =>
      refine ⟨[], ?_, by simp⟩
      apply Equiv.ext
      intro x
      exact (Classical.not_not.mp (fun h => List.not_mem_nil (covers x h))).symm
    | cons x tail ih =>
      by_cases fix : q x = x
      · exact ih q (fun y hy =>
          List.mem_of_ne_of_mem (fun he => hy (he ▸ fix)) (covers y hy))
      · let s : Swap n := (x, q x)
        let q' := swapEquiv s * q
        have moved (y : Station n) (hy : q' y ≠ y) : q y ≠ y ∧ y ≠ x :=
          Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hy
        obtain ⟨rest, restProd, restMoves⟩ := ih q' (fun y hy =>
          List.mem_of_ne_of_mem (moved y hy).2 (covers y (moved y hy).1))
        refine ⟨s :: rest, ?_, ?_⟩
        · simp [q', swapEquiv, s, restProd]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | htail
          · exact ⟨Ne.symm fix, fix, fun eq => fix (q.injective eq)⟩
          · obtain ⟨ne, h₁, h₂⟩ := restMoves t htail
            exact ⟨ne, (moved t.1 h₁).1, (moved t.2 h₂).1⟩
  exact factor (List.finRange n) p (fun x _ => List.mem_finRange x)

theorem unchanged_of_untouched {n : Nat} (I : Instance n) (moves : List (Swap n))
    (x : Station n) (untouched : ¬ Touched moves x) :
    replay I moves x = I.original.toFun x := by
  have preserved (steps : List (Swap n)) (p : Station n → Station n)
      (h : ¬ Touched steps x) :
      (steps.foldl (fun successor swap y => successor (exchange swap y)) p) x = p x := by
    induction steps generalizing p with
    | nil => rfl
    | cons s tail ih =>
      have avoid : x ≠ s.1 ∧ x ≠ s.2 :=
        ⟨fun he => h ⟨s, by simp, Or.inl he⟩, fun he => h ⟨s, by simp, Or.inr he⟩⟩
      have htail : ¬ Touched tail x := by
        rintro ⟨t, ht, eq⟩
        exact h ⟨t, List.mem_cons_of_mem _ ht, eq⟩
      rw [List.foldl_cons, ih _ htail]
      simp [exchange, avoid.1, avoid.2]
  exact preserved moves I.original.toFun untouched

theorem repair_of_protected_target {n : Nat} {I : Instance n} {p : Perm n}
    (pins : ∀ x, I.editable x = false → p.toFun x = I.original.toFun x)
    (target : Target I p) :
    ∃ moves, Repair I moves p ∧ ∀ x, Touched moves x ↔ p.toFun x ≠ I.original.toFun x := by
  let relative := (toEquiv I.original)⁻¹ * toEquiv p
  have changedEq (x : Station n) : relative x = x ↔ p.toFun x = I.original.toFun x := by
    change I.original.invFun (p.toFun x) = x ↔ p.toFun x = I.original.toFun x
    constructor
    · intro h
      exact (I.original.right_inv (p.toFun x)).symm.trans (congrArg I.original.toFun h)
    · intro h
      rw [h, I.original.left_inv]
  have editable (x : Station n) (h : relative x ≠ x) : I.editable x = true := by
    cases he : I.editable x with
    | false => exact (h ((changedEq x).mpr (pins x he))).elim
    | true => rfl
  obtain ⟨moves, prod, used⟩ := factored_on_support relative
  have endEq (x : Station n) : p.toFun x = replay I moves x := by
    rw [replay_product, prod]
    simp [relative]
    rfl
  refine ⟨moves, ⟨fun s hs => ?_, endEq, pins, target⟩, ?_⟩
  · obtain ⟨ne, h₁, h₂⟩ := used s hs
    exact ⟨ne, editable s.1 h₁, editable s.2 h₂⟩
  · intro x
    constructor
    · rintro ⟨s, hs, ht⟩
      obtain ⟨_, h₁, h₂⟩ := used s hs
      rcases ht with rfl | rfl
      · exact fun h => h₁ ((changedEq s.1).mpr h)
      · exact fun h => h₂ ((changedEq s.2).mpr h)
    · intro h
      by_contra untouched
      exact h ((endEq x).trans (unchanged_of_untouched I moves x untouched))

theorem repair_sign {n : Nat} {I : Instance n} {moves : List (Swap n)}
    {p : Perm n} (repair : Repair I moves p) :
    Equiv.Perm.sign (toEquiv p) =
      Equiv.Perm.sign (toEquiv I.original) * (-1 : ℤˣ) ^ moves.length := by
  have endpoint : toEquiv p = toEquiv I.original * (moves.map swapEquiv).prod := by
    apply Equiv.ext
    intro x
    exact (repair.2.1 x).trans (replay_product I moves x)
  rw [endpoint, map_mul]
  congr 1
  have parity (steps : List (Swap n)) (h : Legal I steps) :
      Equiv.Perm.sign (steps.map swapEquiv).prod = (-1 : ℤˣ) ^ steps.length := by
    induction steps with
    | nil => simp
    | cons s tail ih =>
      rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ',
        swapEquiv, Equiv.Perm.sign_swap (h s (by simp)).1]
      rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
  exact parity moves repair.1

private theorem perm_pow {n : Nat} (p : Perm n) (k : Nat) (x : Station n) :
    (toEquiv p ^ k) x = stepPower p.toFun k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    rfl

private theorem sameOrbit_iff_sameCycle {n : Nat} (p : Perm n) (x y : Station n) :
    SameOrbit p x y ↔ (toEquiv p).SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [perm_pow] using hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, (perm_pow p k x).symm.trans hk⟩

theorem sameOrbit_symmetric {n : Nat} (p : Perm n) {x y : Station n}
    (h : SameOrbit p x y) : SameOrbit p y x := by
  exact (sameOrbit_iff_sameCycle p y x).mpr ((sameOrbit_iff_sameCycle p x y).mp h).symm

theorem sameOrbit_transitive {n : Nat} (p : Perm n) {x y z : Station n}
    (h₁ : SameOrbit p x y) (h₂ : SameOrbit p y z) : SameOrbit p x z := by
  exact (sameOrbit_iff_sameCycle p x z).mpr
    (((sameOrbit_iff_sameCycle p x y).mp h₁).trans ((sameOrbit_iff_sameCycle p y z).mp h₂))

private theorem count_eq_card_filter {n : Nat} (P : Station n → Prop) [DecidablePred P] :
    count P = (Finset.univ.filter P).card := by
  unfold count
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter]
  congr 1
  ext x
  simp

theorem changed_le_twice_swaps {n : Nat} {I : Instance n} {moves : List (Swap n)}
    {p : Perm n} (repair : Repair I moves p) : changed I p ≤ 2 * moves.length := by
  classical
  let slots := moves.flatMap fun s => [s.1, s.2]
  have length : slots.length = 2 * moves.length := by
    change (moves.flatMap fun s => [s.1, s.2]).length = 2 * moves.length
    simp
    omega
  have contained : (Finset.univ.filter fun x => p.toFun x ≠ I.original.toFun x) ⊆
      slots.toFinset := by
    intro x hx
    have moved := (Finset.mem_filter.mp hx).2
    have touched : Touched moves x := by
      by_contra ht
      exact moved ((repair.2.1 x).trans (unchanged_of_untouched I moves x ht))
    obtain ⟨s, hs, h | h⟩ := touched
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, hs, by simp [h]⟩)
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, hs, by simp [h]⟩)
  rw [changed, count_eq_card_filter, ← length]
  exact (Finset.card_le_card contained).trans (List.toFinset_card_le slots)

private theorem mixed_station_of_count {n : Nat} {I : Instance n}
    (h : 0 < mixedCount I) : ∃ x, Mixed I x := by
  classical
  unfold mixedCount at h
  rw [count_eq_card_filter] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, (Finset.mem_filter.mp hx).2.2⟩

private theorem mixed_station_in_each_ring {n : Nat} {I : Instance n} {x : Station n}
    (mixed : Mixed I x) (a : Ring) : ∃ z, Mixed I z ∧ I.ring z = a := by
  by_cases h : I.ring x = a
  · exact ⟨x, mixed, h⟩
  · obtain ⟨y, hy, hxy⟩ := mixed
    refine ⟨y, ⟨x, sameOrbit_symmetric I.original hy, Ne.symm hxy⟩, ?_⟩
    cases a <;> cases hx : I.ring x <;> cases hy' : I.ring y <;> simp_all

private theorem mixed_of_sameOrbit {n : Nat} {I : Instance n} {x z : Station n}
    (h : SameOrbit I.original x z) (hr : I.ring x = I.ring z) (mixed : Mixed I z) :
    Mixed I x := by
  obtain ⟨y, hy, hne⟩ := mixed
  exact ⟨y, sameOrbit_transitive I.original h hy, hr ▸ hne⟩

theorem mixedPins_necessary {n : Nat} {I : Instance n}
    (mixed : 0 < mixedCount I) (feasible : Feasible I) : MixedPins I := by
  obtain ⟨moves, p, repair⟩ := feasible
  obtain ⟨w, hw⟩ := mixed_station_of_count mixed
  refine ⟨fun _ h => repair_boundary_editable repair h, ?_⟩
  intro x _ mono
  obtain ⟨z, hz, ringEq⟩ := mixed_station_in_each_ring hw (I.ring x)
  exact repair_cycle_editable repair ringEq.symm
    (fun orbit => mono (mixed_of_sameOrbit orbit ringEq.symm hz))

private theorem cycleRep_unique {n : Nat} {p : Perm n} {x y : Station n}
    (hx : CycleRep p x) (hy : CycleRep p y) (h : SameOrbit p x y) : x = y :=
  le_antisymm (hx y h) (hy x (sameOrbit_symmetric p h))

private theorem cycleRep_exists {n : Nat} (p : Perm n) (x : Station n) :
    ∃ y, SameOrbit p x y ∧ CycleRep p y := by
  classical
  let orbit := Finset.univ.filter (SameOrbit p x)
  have nonempty : orbit.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
  let y := orbit.min' nonempty
  have hy : SameOrbit p x y := (Finset.mem_filter.mp (orbit.min'_mem nonempty)).2
  refine ⟨y, hy, fun z hz => ?_⟩
  exact orbit.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameOrbit_transitive p hy hz⟩)

open Classical in
private noncomputable def orbitReps {n : Nat} (p : Perm n) : Finset (Station n) :=
  Finset.univ.filter (CycleRep p)

private abbrev RepOf {n : Nat} (p : Perm n) := (↑(orbitReps p) : Type)

private noncomputable def representative {n : Nat} (p : Perm n) (x : Station n) : RepOf p :=
  by
    classical
    exact ⟨Classical.choose (cycleRep_exists p x),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (cycleRep_exists p x)).2⟩⟩

private theorem representative_orbit {n : Nat} (p : Perm n) (x : Station n) :
    SameOrbit p x (representative p x).val :=
  (Classical.choose_spec (cycleRep_exists p x)).1

private theorem representative_least {n : Nat} (p : Perm n) (x : RepOf p) :
    CycleRep p x.val := by
  classical
  exact (Finset.mem_filter.mp x.property).2

private theorem representative_fixed {n : Nat} (p : Perm n) (x : RepOf p) :
    representative p x.val = x :=
  Subtype.ext (cycleRep_unique (representative_least p x)
    (representative_least p _) (representative_orbit p _)).symm

private theorem representative_eq_of_orbit {n : Nat} (p : Perm n) {x y : Station n}
    (h : SameOrbit p x y) : representative p x = representative p y :=
  Subtype.ext (cycleRep_unique (representative_least p _) (representative_least p _)
    (sameOrbit_transitive p
      (sameOrbit_symmetric p (representative_orbit p x))
      (sameOrbit_transitive p h (representative_orbit p y))))

private theorem card_orbitReps {n : Nat} (p : Perm n) : (orbitReps p).card = count (CycleRep p) := by
  classical
  rw [count_eq_card_filter]
  rfl

private theorem fixed_iff_cycleRep_and_fixed {n : Nat} (p : Perm n) (x : Station n) :
    p.toFun x = x ↔ CycleRep p x ∧ p.toFun x = x := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_, h⟩
    have eq := ((sameOrbit_iff_sameCycle p x y).mp hy).eq_of_left h
    rw [eq]
  · exact And.right

private theorem card_nonfixed_reps {n : Nat} (p : Perm n) :
    count (fun x => CycleRep p x ∧ p.toFun x ≠ x) =
      (toEquiv p).cycleType.card := by
  classical
  rw [count_eq_card_filter, Equiv.Perm.cycleType_def, Multiset.card_map]
  change (Finset.univ.filter fun x => CycleRep p x ∧ p.toFun x ≠ x).card =
    (toEquiv p).cycleFactorsFinset.card
  let f := toEquiv p
  apply Finset.card_bij (fun x _ => f.cycleOf x)
  · intro x hx
    exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr
      (Finset.mem_filter.mp hx).2.2)
  · intro x hx y hy eq
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have xs : x ∈ f.support := Equiv.Perm.mem_support.mpr hx'.2
    have ys : y ∈ f.support := Equiv.Perm.mem_support.mpr hy'.2
    exact cycleRep_unique hx'.1 hy'.1 ((sameOrbit_iff_sameCycle p x y).mpr
      ((Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support xs ys).mpr eq))
  · intro c hc
    obtain ⟨x, hx⟩ :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    obtain ⟨y, hy, rep⟩ := cycleRep_exists p x
    have eq : c = f.cycleOf y :=
      (Equiv.Perm.cycle_is_cycleOf hx hc).trans
        ((sameOrbit_iff_sameCycle p x y).mp hy).cycleOf_eq
    have moved : y ∈ f.support :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (eq ▸ hc)
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rep,
      Equiv.Perm.mem_support.mp moved⟩, eq.symm⟩

private theorem partition_count {n : Nat} (P Q : Station n → Prop) :
    count P = count (fun x => P x ∧ Q x) + count (fun x => P x ∧ ¬ Q x) := by
  classical
  simp only [count_eq_card_filter]
  rw [← Finset.filter_filter P Q, ← Finset.filter_filter P (fun x => ¬ Q x),
    Finset.card_filter_add_card_filter_not]

private theorem sign_cycleReps {n : Nat} (p : Perm n) :
    Equiv.Perm.sign (toEquiv p) = (-1 : ℤˣ) ^ (n + count (CycleRep p)) := by
  classical
  let f := toEquiv p
  have whole : n = f.support.card + count (fun x => p.toFun x = x) := by
    have h := partition_count (fun _ : Station n => True) (fun x => p.toFun x ≠ x)
    simp only [count_eq_card_filter, Finset.filter_true, Finset.card_fin, true_and, not_not] at h
    rw [count_eq_card_filter]
    simpa [f, Equiv.Perm.support, toEquiv] using h
  have reps : count (CycleRep p) = f.cycleType.card + count (fun x => p.toFun x = x) := by
    rw [partition_count (CycleRep p) (fun x => p.toFun x ≠ x), card_nonfixed_reps]
    simp only [not_not, ← fixed_iff_cycleRep_and_fixed]
    rfl
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have exponent : n + count (CycleRep p) =
      f.support.card + f.cycleType.card + 2 * count (fun x => p.toFun x = x) := by
    omega
  change (-1 : ℤˣ) ^ (f.support.card + f.cycleType.card) = _
  rw [exponent, pow_add _ (f.support.card + f.cycleType.card), pow_mul]
  have square : (-1 : ℤˣ) ^ 2 = 1 := by decide
  simp [square]

private theorem target_rep_count {n : Nat} {I : Instance n} {p : Perm n}
    (h : Target I p) : count (CycleRep p) = 2 := by
  classical
  obtain ⟨x, hx⟩ := I.hasA
  obtain ⟨y, hy⟩ := I.hasB
  obtain ⟨a, ax, ha⟩ := cycleRep_exists p x
  obtain ⟨b, by', hb⟩ := cycleRep_exists p y
  have ringA := ((h x a).mp ax).symm.trans hx
  have ringB := ((h y b).mp by').symm.trans hy
  have ab : a ≠ b := fun eq => Ring.noConfusion (ringA.symm.trans (eq ▸ ringB))
  rw [count_eq_card_filter]
  have reps : Finset.univ.filter (CycleRep p) = {a, b} := by
    ext z
    constructor
    · intro hz
      have rep := (Finset.mem_filter.mp hz).2
      cases hr : I.ring z
      · have eq := cycleRep_unique rep ha ((h z a).mpr (hr.trans ringA.symm))
        simp [eq]
      · have eq := cycleRep_unique rep hb ((h z b).mpr (hr.trans ringB.symm))
        simp [eq]
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  rw [reps]
  simp [ab]

theorem repair_swap_parity {n : Nat} {I : Instance n} {p : Perm n} {moves : List (Swap n)}
    (repair : Repair I moves p) : moves.length % 2 = (mixedCount I + monoCount I) % 2 := by
  have total : count (CycleRep I.original) = mixedCount I + monoCount I :=
    partition_count (CycleRep I.original) (Mixed I)
  have sg := repair_sign repair
  rw [sign_cycleReps, sign_cycleReps, target_rep_count repair.2.2.2, total, ← pow_add] at sg
  have residues : (n + 2) % 2 = (n + (mixedCount I + monoCount I) + moves.length) % 2 := by
    have sgInt := congrArg (fun u : ℤˣ => (u : ℤ)) sg
    push_cast at sgInt
    rw [neg_one_pow_eq_pow_mod_two (n + 2),
      neg_one_pow_eq_pow_mod_two (n + (mixedCount I + monoCount I) + moves.length)] at sgInt
    have first : (n + 2) % 2 = 0 ∨ (n + 2) % 2 = 1 := by omega
    have second : (n + (mixedCount I + monoCount I) + moves.length) % 2 = 0 ∨
        (n + (mixedCount I + monoCount I) + moves.length) % 2 = 1 := by omega
    rcases first with a | a <;> rcases second with b | b <;> simp_all
  omega

private theorem value_on_orbit {n : Nat} {p : Perm n} {A : Type}
    (value : Station n → A) (constant : ∀ x, value (p.toFun x) = value x)
    {x y : Station n} (orbit : SameOrbit p x y) : value y = value x := by
  obtain ⟨k, rfl⟩ := orbit
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (constant _).trans ih

private theorem value_after_fold_swaps {n : Nat} {start : Station n → Station n}
    {moves : List (Swap n)} {A : Type} (value : Station n → A)
    (original : ∀ x, value (start x) = value x)
    (agrees : ∀ s ∈ moves, value s.1 = value s.2) :
    ∀ x, value ((moves.foldl (fun next swap y => next (exchange swap y)) start) x) = value x := by
  have follows (steps : List (Swap n)) (succ : Station n → Station n)
      (h : ∀ x, value (succ x) = value x)
      (hs : ∀ s ∈ steps, value s.1 = value s.2) :
      ∀ x, value ((steps.foldl (fun next swap y => next (exchange swap y)) succ) x) = value x := by
    induction steps generalizing succ with
    | nil => exact h
    | cons s tail ih =>
      rw [List.foldl_cons]
      apply ih
      · intro x
        rw [h]
        have eq := hs s (by simp)
        by_cases h₁ : x = s.1
        · simp [exchange, h₁, eq]
        · by_cases h₂ : x = s.2
          · have different : s.2 ≠ s.1 := h₂ ▸ h₁
            simp [exchange, h₂, different, eq]
          · simp [exchange, h₁, h₂]
      · exact fun s hmem => hs s (List.mem_cons_of_mem _ hmem)
  exact follows moves start original agrees

private theorem original_cycles_le_swaps_add_final_cycles {n : Nat} {original p : Perm n}
    {moves : List (Swap n)}
    (endpoint : ∀ x, p.toFun x =
      (moves.foldl (fun next swap y => next (exchange swap y)) original.toFun) x) :
    count (CycleRep original) ≤ moves.length + count (CycleRep p) := by
  classical
  let repOf := representative original
  let readings : (RepOf original → ℚ) →ₗ[ℚ] (RepOf p → ℚ) × (Fin moves.length → ℚ) :=
    { toFun := fun f => (fun x => f (repOf x.val),
        fun i => f (repOf moves[i].1) - f (repOf moves[i].2))
      map_add' := fun f g => by
        refine Prod.ext rfl ?_
        funext i
        simp [Pi.add_apply, add_sub_add_comm]
      map_smul' := fun c f => by
        refine Prod.ext rfl ?_
        funext i
        simp [Pi.smul_apply, mul_sub] }
  have zero (f : RepOf original → ℚ) (h : readings f = 0) : f = 0 := by
    have atRep (x : RepOf p) : f (repOf x.val) = 0 := congrArg (fun z => z.1 x) h
    let values (x : Station n) := f (repOf x)
    have before (x : Station n) : values (original.toFun x) = values x :=
      congrArg f (representative_eq_of_orbit original ⟨1, rfl⟩).symm
    have agrees (s : Swap n) (hs : s ∈ moves) : values s.1 = values s.2 := by
      obtain ⟨i, hi⟩ := List.get_of_mem hs
      change moves[i] = s at hi
      have diff : values moves[i].1 - values moves[i].2 = 0 :=
        congrArg (fun z => z.2 i) h
      rw [hi] at diff
      exact sub_eq_zero.mp diff
    have final (x : Station n) : values (p.toFun x) = values x := by
      rw [endpoint x]
      exact value_after_fold_swaps values before agrees x
    funext x
    have valZero : values x.val = 0 :=
      (value_on_orbit values final (representative_orbit p x.val)).symm.trans (atRep _)
    simpa only [values, repOf, representative_fixed, Pi.zero_apply] using valZero
  have injective : Function.Injective readings := by
    intro f g eq
    exact sub_eq_zero.mp (zero (f - g) (by rw [map_sub, eq, sub_self]))
  have dim := LinearMap.finrank_le_finrank_of_injective injective
  rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin] at dim
  simpa only [RepOf, Fintype.card_coe, card_orbitReps, Nat.add_comm] using dim

theorem repair_original_cycles_le_swaps_add_two {n : Nat} {I : Instance n} {p : Perm n}
    {moves : List (Swap n)} (repair : Repair I moves p) :
    mixedCount I + monoCount I ≤ moves.length + 2 := by
  have lower := original_cycles_le_swaps_add_final_cycles repair.2.1
  rw [target_rep_count repair.2.2.2, partition_count (CycleRep I.original) (Mixed I)] at lower
  exact lower

private theorem mono_count_split {n : Nat} (I : Instance n) :
    monoCount I = ringCount I Ring.A + ringCount I Ring.B := by
  unfold monoCount ringCount
  rw [partition_count _ (fun x => I.ring x = Ring.A)]
  have complement (x : Station n) : (¬ I.ring x = Ring.A) = (I.ring x = Ring.B) := by
    cases I.ring x <;> simp
  simp only [complement, and_assoc]

private theorem unmixed_ring_count_pos {n : Nat} (I : Instance n)
    (unmixed : mixedCount I = 0) (a : Ring) : 0 < ringCount I a := by
  classical
  have has : ∃ x, I.ring x = a := by
    cases a
    exacts [I.hasA, I.hasB]
  obtain ⟨x, hx⟩ := has
  obtain ⟨y, hy, rep⟩ := cycleRep_exists I.original x
  have mono : ¬ Mixed I y := by
    intro mixed
    have useful : 0 < mixedCount I := by
      rw [mixedCount, count_eq_card_filter]
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rep, mixed⟩⟩
    omega
  have ringEq : I.ring y = a := by
    by_contra different
    exact mono ⟨x, sameOrbit_symmetric I.original hy, by simpa [hx] using different⟩
  rw [ringCount, count_eq_card_filter]
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rep, mono, ringEq⟩⟩

theorem unmixed_swaps_lower {n : Nat} {I : Instance n} {p : Perm n} {moves : List (Swap n)}
    (repair : Repair I moves p) (unmixed : mixedCount I = 0) :
    (ringCount I Ring.A - 1) + (ringCount I Ring.B - 1) ≤ moves.length := by
  have lower := repair_original_cycles_le_swaps_add_two repair
  rw [unmixed, zero_add, mono_count_split] at lower
  have ha := unmixed_ring_count_pos I unmixed Ring.A
  have hb := unmixed_ring_count_pos I unmixed Ring.B
  omega

private def ofEquiv {n : Nat} (e : Equiv.Perm (Station n)) : Perm n :=
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

@[simp] private theorem toEquiv_ofEquiv {n : Nat} (e : Equiv.Perm (Station n)) :
    toEquiv (ofEquiv e) = e := by
  apply Equiv.ext
  intro x
  rfl

private def swapSuccessors {n : Nat} (p : Perm n) (s : Swap n) : Perm n :=
  ofEquiv (toEquiv p * swapEquiv s)

private theorem swapSuccessors_apply {n : Nat} (p : Perm n) (s : Swap n) (x : Station n) :
    (swapSuccessors p s).toFun x = p.toFun (exchange s x) := by
  change (toEquiv p * swapEquiv s) x = p.toFun (exchange s x)
  rw [Equiv.Perm.mul_apply, swapEquiv_apply]
  rfl

private theorem orbit_of_step_closed {n : Nat} (p : Perm n) {P : Station n → Prop}
    (closed : ∀ x, P x → P (p.toFun x)) {x y : Station n} (hx : P x)
    (orbit : SameOrbit p x y) : P y := by
  obtain ⟨k, rfl⟩ := orbit
  induction k with
  | zero => exact hx
  | succ k ih => exact closed _ ih

private theorem swapped_slots_join {n : Nat} (p : Perm n) (a b : Station n)
    (separate : ¬ SameOrbit p a b) : SameOrbit (swapSuccessors p (a, b)) a b := by
  let q := swapSuccessors p (a, b)
  have ne : a ≠ b := fun eq => separate ⟨0, eq⟩
  have afterA : q.toFun a = p.toFun b := by
    rw [swapSuccessors_apply]
    simp [exchange]
  have fromB : SameOrbit p (p.toFun b) b := sameOrbit_symmetric p ⟨1, rfl⟩
  obtain ⟨k, endOfPath⟩ := fromB
  have walks (j : Nat) :
      SameOrbit q a (stepPower p.toFun j (p.toFun b)) ∨ SameOrbit q a b := by
    induction j with
    | zero => exact Or.inl ⟨1, afterA⟩
    | succ j ih =>
      rcases ih with following | done
      · let current := stepPower p.toFun j (p.toFun b)
        by_cases atB : current = b
        · exact Or.inr (atB ▸ following)
        · have notA : current ≠ a := by
            intro atA
            exact separate (sameOrbit_symmetric p (sameOrbit_transitive p
              (show SameOrbit p b (p.toFun b) from ⟨1, rfl⟩) ⟨j, atA⟩))
          have step : q.toFun current = p.toFun current := by
            rw [swapSuccessors_apply]
            simp [exchange, notA, atB]
          exact Or.inl (sameOrbit_transitive q following ⟨1, step⟩)
      · exact Or.inr done
  simpa only [endOfPath, or_self] using walks k

private def joinLabel {A : Type} [DecidableEq A] (a b x : A) : A :=
  if x = b then a else x

private theorem join_orbits {n : Nat} (p : Perm n) (a b : Station n)
    {A : Type} [DecidableEq A] (labels : Station n → A)
    (old : ∀ x y, SameOrbit p x y ↔ labels x = labels y)
    (separate : labels a ≠ labels b) (x y : Station n) :
    SameOrbit (swapSuccessors p (a, b)) x y ↔
      joinLabel (labels a) (labels b) (labels x) = joinLabel (labels a) (labels b) (labels y) := by
  let q := swapSuccessors p (a, b)
  let merged := joinLabel (labels a) (labels b) ∘ labels
  have ne : a ≠ b := fun h => separate (congrArg labels h)
  have joined := swapped_slots_join p a b (fun h => separate ((old a b).mp h))
  have oldStep (x : Station n) : labels (p.toFun x) = labels x :=
    ((old x (p.toFun x)).mp ⟨1, rfl⟩).symm
  have mergedStep (x : Station n) : merged (q.toFun x) = merged x := by
    rw [swapSuccessors_apply]
    change joinLabel _ _ (labels (p.toFun (exchange (a, b) x))) = joinLabel _ _ (labels x)
    rw [oldStep]
    by_cases hx : x = a
    · simp [exchange, joinLabel, hx, separate]
    · by_cases hy : x = b
      · simp [exchange, joinLabel, hy, Ne.symm ne, separate]
      · simp [exchange, hx, hy]
  have oldStill {u v : Station n} (h : SameOrbit p u v) : SameOrbit q u v := by
    apply orbit_of_step_closed p (P := SameOrbit q u) _ ⟨0, rfl⟩ h
    intro z hz
    by_cases az : z = a
    · subst z
      apply sameOrbit_transitive q (sameOrbit_transitive q hz joined)
      refine ⟨1, ?_⟩
      change (swapSuccessors p (a, b)).toFun b = p.toFun a
      rw [swapSuccessors_apply]
      simp [exchange, Ne.symm ne]
    · by_cases bz : z = b
      · subst z
        apply sameOrbit_transitive q
          (sameOrbit_transitive q hz (sameOrbit_symmetric q joined))
        refine ⟨1, ?_⟩
        change (swapSuccessors p (a, b)).toFun a = p.toFun b
        rw [swapSuccessors_apply]
        simp [exchange]
      · exact sameOrbit_transitive q hz ⟨1, by
          change (swapSuccessors p (a, b)).toFun z = p.toFun z
          rw [swapSuccessors_apply]
          simp [exchange, az, bz]⟩
  constructor
  · intro h
    exact (value_on_orbit merged mergedStep h).symm
  · intro h
    by_cases hx : labels x = labels b <;> by_cases hy : labels y = labels b
    · exact oldStill ((old x y).mpr (hx.trans hy.symm))
    · have eq : labels a = labels y := by simpa [joinLabel, hx, hy] using h
      exact sameOrbit_transitive q
        (sameOrbit_transitive q (oldStill ((old x b).mpr hx)) (sameOrbit_symmetric q joined))
        (oldStill ((old a y).mpr eq))
    · have eq : labels x = labels a := by simpa [joinLabel, hx, hy] using h
      exact sameOrbit_transitive q
        (sameOrbit_transitive q (oldStill ((old x a).mpr eq)) joined)
        (oldStill ((old b y).mpr hy.symm))
    · exact oldStill ((old x y).mpr (by simpa [joinLabel, hx, hy] using h))

private def starEnd {n : Nat} (p : Perm n) (anchor : Station n) (tail : List (Station n)) : Perm n :=
  tail.foldl (fun perm slot => swapSuccessors perm (anchor, slot)) p

private def starLabel {A : Type} [DecidableEq A] (a : A) (tail : List A) (x : A) : A :=
  if x ∈ tail then a else x

private theorem star_orbits {n : Nat} {A : Type} [DecidableEq A] (p : Perm n)
    (a : Station n) (tail : List (Station n)) (label : Station n → A)
    (old : ∀ x y, SameOrbit p x y ↔ label x = label y)
    (distinct : (label a :: tail.map label).Nodup) (x y : Station n) :
    SameOrbit (starEnd p a tail) x y ↔
      starLabel (label a) (tail.map label) (label x) =
        starLabel (label a) (tail.map label) (label y) := by
  induction tail generalizing p label with
  | nil => simpa [starEnd, starLabel] using old x y
  | cons b tail ih =>
    have notAll := (List.nodup_cons.mp distinct).1
    have tailDistinct := List.nodup_cons.mp (List.nodup_cons.mp distinct).2
    have ne : label a ≠ label b := fun h => notAll (by simp [h])
    have ha : label a ∉ tail.map label := fun h => notAll (by simp [h])
    have hb : label b ∉ tail.map label := tailDistinct.1
    let next (z : Station n) := joinLabel (label a) (label b) (label z)
    have nextA : next a = label a := by simp [next, joinLabel]
    have mapped : tail.map next = tail.map label := by
      apply List.map_congr_left
      intro z hz
      have neq : label z ≠ label b := fun h => hb (List.mem_map.mpr ⟨z, hz, h⟩)
      simp [next, joinLabel, neq]
    have nodup : (next a :: tail.map next).Nodup := by
      rw [nextA, mapped]
      exact List.nodup_cons.mpr ⟨ha, tailDistinct.2⟩
    have joined := join_orbits p a b label old ne
    have result := ih (swapSuccessors p (a, b)) next joined nodup
    have collapse (z : Station n) :
        starLabel (next a) (tail.map next) (next z) =
          starLabel (label a) ((b :: tail).map label) (label z) := by
      rw [nextA, mapped]
      by_cases eq : label z = label b
      · simp [next, joinLabel, starLabel, eq]
      · simp [next, joinLabel, starLabel, eq]
    change SameOrbit (starEnd (swapSuccessors p (a, b)) a tail) x y ↔ _
    simpa only [collapse] using result

private theorem star_replays {n : Nat} (p : Perm n) (anchor : Station n)
    (tail : List (Station n)) (x : Station n) :
    (starEnd p anchor tail).toFun x =
      ((tail.map (fun slot => (anchor, slot))).foldl
        (fun successor swap y => successor (exchange swap y)) p.toFun) x := by
  induction tail generalizing p with
  | nil => rfl
  | cons s tail ih =>
    change (starEnd (swapSuccessors p (anchor, s)) anchor tail).toFun x = _
    rw [ih, List.map_cons, List.foldl_cons]
    rfl

private def relativePerm {n : Nat} (I : Instance n) (p : Perm n) : Perm n :=
  ofEquiv ((toEquiv I.original)⁻¹ * toEquiv p)

private theorem original_of_relative {n : Nat} (I : Instance n) (p : Perm n) (x : Station n) :
    I.original.toFun ((relativePerm I p).toFun x) = p.toFun x :=
  I.original.right_inv _

private theorem relative_cycles_budget {n : Nat} {I : Instance n} {p : Perm n}
    {moves : List (Swap n)} (repair : Repair I moves p) :
    n ≤ moves.length + (orbitReps (relativePerm I p)).card := by
  classical
  let one := ofEquiv (1 : Equiv.Perm (Station n))
  have endpoint (x : Station n) : (relativePerm I p).toFun x =
      (moves.foldl (fun next s y => next (exchange s y)) one.toFun) x := by
    change I.original.invFun (p.toFun x) =
      (moves.foldl (fun next s y => next (exchange s y)) (⇑(1 : Equiv.Perm (Station n)))) x
    rw [repair.2.1, replay_product, fold_swaps_product, one_mul]
    exact I.original.left_inv _
  have h := original_cycles_le_swaps_add_final_cycles endpoint
  have reps : Finset.univ.filter (CycleRep one) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro y hy
    have hsame := (sameOrbit_iff_sameCycle one x y).mp hy
    change (1 : Equiv.Perm (Station n)).SameCycle x y at hsame
    simpa only [Equiv.Perm.sameCycle_one.mp hsame] using le_refl y
  rw [count_eq_card_filter, reps, Finset.card_fin, ← card_orbitReps] at h
  exact h

private theorem adjacent_factors {n : Nat} (cycle : List (Station n)) (nodup : cycle.Nodup) :
    ∃ moves : List (Swap n), (moves.map swapEquiv).prod = cycle.formPerm ∧
      moves.length = cycle.length - 1 ∧
      ∀ s ∈ moves, s.1 ≠ s.2 ∧ s.1 ∈ cycle ∧ s.2 ∈ cycle := by
  induction cycle with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons a tail ih =>
    cases tail with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons b tail =>
      obtain ⟨moves, prod, len, valid⟩ := ih nodup.of_cons
      refine ⟨(a, b) :: moves, ?_, ?_, ?_⟩
      · simp [swapEquiv, prod]
      · simp [len]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hm
        · exact ⟨fun eq => (List.nodup_cons.mp nodup).1 (List.mem_cons.mpr (Or.inl eq)),
            by simp, by simp⟩
        · obtain ⟨ne, h₁, h₂⟩ := valid s hm
          exact ⟨ne, List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂⟩

private theorem exact_factor_on_support {n : Nat} (p : Perm n) :
    ∃ moves : List (Swap n), (moves.map swapEquiv).prod = toEquiv p ∧
      moves.length + (orbitReps p).card = n ∧
      ∀ s ∈ moves, s.1 ≠ s.2 ∧ p.toFun s.1 ≠ s.1 ∧ p.toFun s.2 ≠ s.2 := by
  classical
  let f := toEquiv p
  let cycles := f.cycleFactorsFinset.toList
  have spec := (Equiv.Perm.cycleFactorsFinset_eq_list_toFinset
    (Finset.nodup_toList f.cycleFactorsFinset)).mp
    (Finset.toList_toFinset f.cycleFactorsFinset).symm
  have factors (cs : List (Equiv.Perm (Station n)))
      (valid : ∀ g ∈ cs, g ∈ f.cycleFactorsFinset) :
      ∃ moves : List (Swap n), (moves.map swapEquiv).prod = cs.prod ∧
        moves.length + cs.length = (cs.map fun c => c.support.card).sum ∧
        ∀ s ∈ moves, s.1 ≠ s.2 ∧ s.1 ∈ f.support ∧ s.2 ∈ f.support := by
    induction cs with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons c tail ih =>
      have hc := valid c (by simp)
      have cyclic := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      obtain ⟨x, hx⟩ := cyclic.nonempty_support
      let entries := c.toList x
      have same : entries.formPerm = c := (Equiv.Perm.formPerm_toList c x).trans
        (cyclic.cycleOf_eq (Equiv.Perm.mem_support.mp hx))
      have size : entries.length = c.support.card := by
        rw [Equiv.Perm.length_toList, cyclic.cycleOf_eq (Equiv.Perm.mem_support.mp hx)]
      obtain ⟨first, prod₁, len₁, on₁⟩ := adjacent_factors entries (Equiv.Perm.nodup_toList c x)
      obtain ⟨rest, prod₂, len₂, on₂⟩ := ih (fun g hg => valid g (List.mem_cons_of_mem _ hg))
      refine ⟨first ++ rest, ?_, ?_, ?_⟩
      · simp [prod₁, prod₂, same]
      · have pos := Finset.card_pos.mpr cyclic.nonempty_support
        simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
        omega
      · intro s hs
        rcases List.mem_append.mp hs with h₁ | h₂
        · obtain ⟨ne, left, right⟩ := on₁ s h₁
          exact ⟨ne,
            Equiv.Perm.mem_cycleFactorsFinset_support_le hc
              ((Equiv.Perm.mem_toList_iff.mp left).1.mem_support_iff.mp hx),
            Equiv.Perm.mem_cycleFactorsFinset_support_le hc
              ((Equiv.Perm.mem_toList_iff.mp right).1.mem_support_iff.mp hx)⟩
        · exact on₂ s h₂
  obtain ⟨moves, prod, len, used⟩ := factors cycles (fun c h => Finset.mem_toList.mp h)
  have typeEq : f.cycleType = (cycles.map fun c => c.support.card : List Nat) :=
    Equiv.Perm.cycleType_eq _ spec.2.2 spec.1 spec.2.1
  have sum : (cycles.map fun c => c.support.card).sum = f.support.card := by
    simpa [typeEq] using Equiv.Perm.sum_cycleType f
  have factorCount : cycles.length = f.cycleType.card := by
    simp [typeEq]
  rw [sum, factorCount] at len
  have whole : n = f.support.card + count (fun x => p.toFun x = x) := by
    have h := partition_count (fun _ : Station n => True) (fun x => p.toFun x ≠ x)
    simp only [count_eq_card_filter, Finset.filter_true, Finset.card_fin, true_and, not_not] at h
    rw [count_eq_card_filter]
    simpa [f, Equiv.Perm.support, toEquiv] using h
  have repCount : (orbitReps p).card = f.cycleType.card + count (fun x => p.toFun x = x) := by
    rw [card_orbitReps, partition_count (CycleRep p) (fun x => p.toFun x ≠ x), card_nonfixed_reps]
    simp only [not_not, ← fixed_iff_cycleRep_and_fixed]
    rfl
  refine ⟨moves, prod.trans spec.2.2, by omega, fun s hs => ?_⟩
  obtain ⟨ne, h₁, h₂⟩ := used s hs
  exact ⟨ne, Equiv.Perm.mem_support.mp h₁, Equiv.Perm.mem_support.mp h₂⟩

theorem repair_of_protected_target_exact_length {n : Nat} {I : Instance n} {p : Perm n}
    (pins : ∀ x, I.editable x = false → p.toFun x = I.original.toFun x)
    (target : Target I p) :
    ∃ moves, Repair I moves p ∧
      moves.length + count (CycleRep (relativePerm I p)) = n ∧
      ∀ x, Touched moves x ↔ p.toFun x ≠ I.original.toFun x := by
  classical
  let d := relativePerm I p
  have changedEq (x : Station n) : d.toFun x = x ↔ p.toFun x = I.original.toFun x := by
    constructor
    · intro h
      exact (original_of_relative I p x).symm.trans (congrArg I.original.toFun h)
    · intro h
      change I.original.invFun (p.toFun x) = x
      rw [h, I.original.left_inv]
  have edited (x : Station n) (h : d.toFun x ≠ x) : I.editable x = true := by
    cases eq : I.editable x
    · exact (h ((changedEq x).mpr (pins x eq))).elim
    · rfl
  obtain ⟨moves, prod, len, used⟩ := exact_factor_on_support d
  have endpoint (x : Station n) : p.toFun x = replay I moves x := by
    rw [replay_product, prod, Equiv.Perm.mul_apply]
    exact (original_of_relative I p x).symm
  refine ⟨moves, ⟨fun s hs => ?_, endpoint, pins, target⟩, ?_, ?_⟩
  · obtain ⟨distinct, h₁, h₂⟩ := used s hs
    exact ⟨distinct, edited s.1 h₁, edited s.2 h₂⟩
  · simpa only [d, card_orbitReps] using len
  · intro x
    constructor
    · rintro ⟨s, hs, h | h⟩
      · exact fun eq => (used s hs).2.1 ((changedEq s.1).mpr (h ▸ eq))
      · exact fun eq => (used s hs).2.2 ((changedEq s.2).mpr (h ▸ eq))
    · intro h
      by_contra untouched
      exact h ((endpoint x).trans (unchanged_of_untouched I moves x untouched))

private theorem orbit_transition {n : Nat} (p : Perm n) (labels : Station n → Ring)
    {x y : Station n} (h : SameOrbit p x y) (ha : labels x = Ring.A) (hb : labels y = Ring.B) :
    ∃ z, SameOrbit p x z ∧ labels z = Ring.A ∧ labels (p.toFun z) = Ring.B := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact (Ring.noConfusion (ha.symm.trans hb))
  | succ k ih =>
    cases hcur : labels (stepPower p.toFun k x)
    · exact ⟨_, ⟨k, rfl⟩, hcur, hb⟩
    · exact ih hcur

private theorem relative_orbit_has_B_boundary {n : Nat} {I : Instance n} {p : Perm n}
    (target : Target I p) (x y : Station n)
    (orbit : SameOrbit (relativePerm I p) x y) (boundary : Boundary I y) :
    ∃ z, SameOrbit (relativePerm I p) x z ∧ Boundary I z ∧ I.ring z = Ring.B := by
  let d := relativePerm I p
  cases hy : I.ring y
  · let u := d.invFun y
    have step : d.toFun u = y := d.right_inv y
    have paths : SameOrbit d y u := sameOrbit_symmetric d ⟨1, step⟩
    have hb : I.ring u = Ring.B := by
      have eq := target_successor_ring target u
      rw [← original_of_relative I p u, step] at eq
      cases hu : I.ring u
      · exact (boundary (hy.trans (hu.symm.trans eq))).elim
      · rfl
    obtain ⟨z, hz, ha, hb⟩ := orbit_transition d I.ring paths hy hb
    have hz' : SameOrbit d z (d.toFun z) := ⟨1, rfl⟩
    refine ⟨d.toFun z, sameOrbit_transitive d (sameOrbit_transitive d orbit hz) hz', ?_, hb⟩
    intro same
    have endEq := target_successor_ring target z
    rw [← original_of_relative I p z] at endEq
    exact Ring.noConfusion (ha.symm.trans (endEq.trans (same.symm.trans hb)))
  · exact ⟨y, orbit, boundary, hy⟩

private theorem mixed_count_le_boundaryPairs {n : Nat} (I : Instance n) :
    mixedCount I ≤ boundaryPairs I := by
  classical
  let reps := Finset.univ.filter fun x => CycleRep I.original x ∧ Mixed I x
  let ab := Finset.univ.filter fun x => Boundary I x ∧ I.ring x = Ring.A
  have select (x : Station n) (hx : x ∈ reps) : ∃ y, SameOrbit I.original x y ∧ y ∈ ab := by
    obtain ⟨z, hz, different⟩ := (Finset.mem_filter.mp hx).2.2
    have pair (a b : Station n) (ha : SameOrbit I.original x a) (hb : SameOrbit I.original x b)
        (ra : I.ring a = Ring.A) (rb : I.ring b = Ring.B) :
        ∃ y, SameOrbit I.original x y ∧ y ∈ ab := by
      obtain ⟨y, hy, rya, ryb⟩ := orbit_transition I.original I.ring
        (sameOrbit_transitive I.original (sameOrbit_symmetric I.original ha) hb) ra rb
      exact ⟨y, sameOrbit_transitive I.original ha hy, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun eq => Ring.noConfusion (rya.symm.trans (eq.trans ryb)), rya⟩⟩
    cases ha : I.ring x <;> cases hb : I.ring z
    · exact (different (ha.trans hb.symm)).elim
    · exact pair x z ⟨0, rfl⟩ hz ha hb
    · exact pair z x hz ⟨0, rfl⟩ hb ha
    · exact (different (ha.trans hb.symm)).elim
  have bound : reps.card ≤ ab.card := by
    apply Finset.card_le_card_of_injOn (fun x =>
      if h : x ∈ reps then Classical.choose (select x h) else x)
    · intro x hx
      change x ∈ reps at hx
      change (if h : x ∈ reps then Classical.choose (select x h) else x) ∈ ab
      simpa only [dite_eq_left hx] using (Classical.choose_spec (select x hx)).2
    · intro x hx y hy eq
      change x ∈ reps at hx
      change y ∈ reps at hy
      simp only [dite_eq_left hx, dite_eq_left hy] at eq
      have first := (Classical.choose_spec (select x hx)).1
      have second := (Classical.choose_spec (select y hy)).1
      rw [← eq] at second
      exact cycleRep_unique (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
        (sameOrbit_transitive I.original first (sameOrbit_symmetric I.original second))
  simpa only [mixedCount, boundaryPairs, count_eq_card_filter, reps, ab] using bound

private theorem mixed_invariant {n : Nat} {I : Instance n} {x y : Station n}
    (h : SameOrbit I.original x y) : Mixed I x ↔ Mixed I y := by
  constructor
  · intro mixed
    by_cases same : I.ring y = I.ring x
    · exact mixed_of_sameOrbit (sameOrbit_symmetric I.original h) same mixed
    · exact ⟨x, sameOrbit_symmetric I.original h, same⟩
  · intro mixed
    by_cases same : I.ring x = I.ring y
    · exact mixed_of_sameOrbit h same mixed
    · exact ⟨y, h, same⟩

set_option maxHeartbeats 800000 in
private theorem mixed_swap_base {n : Nat} {I : Instance n} {p : Perm n}
    {moves : List (Swap n)} (repair : Repair I moves p) (mixed : 0 < mixedCount I) :
    boundaryPairs I + monoCount I ≤ moves.length := by
  classical
  let d := relativePerm I p
  let eligible (r : RepOf d) := ∃ z, SameOrbit d r.val z ∧ Boundary I z ∧ I.ring z = Ring.B
  let pivot (r : RepOf d) := if h : eligible r then Classical.choose h else r.val
  have pivotOrbit (r : RepOf d) : SameOrbit d r.val (pivot r) := by
    by_cases h : eligible r
    · simpa only [pivot, dite_eq_left h] using (Classical.choose_spec h).1
    · simpa only [pivot, dite_eq_right h] using (show SameOrbit d r.val r.val from ⟨0, rfl⟩)
  have pivotB (r : RepOf d) (h : eligible r) : Boundary I (pivot r) ∧ I.ring (pivot r) = Ring.B := by
    simpa only [pivot, dite_eq_left h] using (Classical.choose_spec h).2
  have pivotInj : Function.Injective pivot := by
    intro r s eq
    have hs := pivotOrbit s
    rw [← eq] at hs
    exact Subtype.ext (cycleRep_unique (representative_least d r) (representative_least d s)
      (sameOrbit_transitive d (pivotOrbit r) (sameOrbit_symmetric d hs)))
  let pivots := Finset.univ.image pivot
  let ab := Finset.univ.filter fun x => Boundary I x ∧ I.ring x = Ring.A
  let checks := Finset.univ.filter fun x => ¬ Boundary I x ∧ x ∉ pivots
  have cardPivots : pivots.card = (orbitReps d).card := by
    simp [pivots, Finset.card_image_of_injective _ pivotInj, RepOf]
  have pivotNotA : Disjoint pivots ab := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hA
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    have ⟨boundary, ha⟩ := (Finset.mem_filter.mp hA).2
    have existsB : eligible r :=
      relative_orbit_has_B_boundary repair.2.2.2 r.val (pivot r) (pivotOrbit r) boundary
    exact Ring.noConfusion (ha.symm.trans (pivotB r existsB).2)
  have checksDisjoint : Disjoint checks (pivots ∪ ab) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx other
    obtain ⟨notBoundary, notPivot⟩ := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp other with hpiv | hA
    · exact notPivot hpiv
    · exact notBoundary (Finset.mem_filter.mp hA).2.1
  have capacity : checks.card + (orbitReps d).card + boundaryPairs I ≤ n := by
    have upper : (checks ∪ (pivots ∪ ab)).card ≤ n := by
      simpa using (Finset.card_le_univ (checks ∪ (pivots ∪ ab)))
    rw [Finset.card_union_of_disjoint checksDisjoint, Finset.card_union_of_disjoint pivotNotA,
      cardPivots] at upper
    rw [boundaryPairs, count_eq_card_filter]
    change checks.card + (orbitReps d).card + ab.card ≤ n
    omega
  let mono := Finset.univ.filter fun x => CycleRep I.original x ∧ ¬ Mixed I x
  let rOrig (x : Station n) := (representative I.original x).val
  let read (f : (↑mono : Type) → ℚ) (x : Station n) : ℚ :=
    if h : rOrig x ∈ mono then f ⟨rOrig x, h⟩ else 0
  have readOrbit (f : (↑mono : Type) → ℚ) {x y : Station n}
      (h : SameOrbit I.original x y) : read f x = read f y := by
    have eq : rOrig x = rOrig y := congrArg Subtype.val (representative_eq_of_orbit I.original h)
    simp only [read, eq]
  have readMixed (f : (↑mono : Type) → ℚ) (x : Station n) (hm : Mixed I x) : read f x = 0 := by
    have notIn : rOrig x ∉ mono := fun h =>
      (Finset.mem_filter.mp h).2.2 ((mixed_invariant (representative_orbit I.original x)).mp hm)
    simp [read, notIn]
  have readBoundary (f : (↑mono : Type) → ℚ) (x : Station n)
      (h : Boundary I x) : read f x = 0 :=
    readMixed f x ⟨I.original.toFun x, ⟨1, rfl⟩, h⟩
  let measurements : ((↑mono : Type) → ℚ) →ₗ[ℚ] ((↑checks : Type) → ℚ) :=
    { toFun := fun f x => read f x.val - read f (pivot (representative d x.val))
      map_add' := fun f g => by
        funext x
        by_cases hl : rOrig x.val ∈ mono <;>
          by_cases hr : rOrig (pivot (representative d x.val)) ∈ mono <;>
          simp [read, hl, hr, Pi.add_apply, add_sub_add_comm, add_comm]
      map_smul' := fun c f => by
        funext x
        by_cases hl : rOrig x.val ∈ mono <;>
          by_cases hr : rOrig (pivot (representative d x.val)) ∈ mono <;>
          simp [read, hl, hr, Pi.smul_apply, mul_sub] }
  have zero (f : (↑mono : Type) → ℚ) (h : measurements f = 0) : f = 0 := by
    have toPivot (x : Station n) : read f x = read f (pivot (representative d x)) := by
      by_cases marked : x ∈ pivots
      · obtain ⟨r, _, eq⟩ := Finset.mem_image.mp marked
        have repEq : representative d x = r := by
          rw [← eq, ← representative_eq_of_orbit d (pivotOrbit r), representative_fixed]
        rw [repEq, eq]
      · by_cases boundary : Boundary I x
        · have orbit := sameOrbit_symmetric d (representative_orbit d x)
          have eligibleRep : eligible (representative d x) :=
            relative_orbit_has_B_boundary repair.2.2.2 _ x orbit boundary
          rw [readBoundary f x boundary, readBoundary f _ (pivotB _ eligibleRep).1]
        · have mem : x ∈ checks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, boundary, marked⟩
          have diff : read f x - read f (pivot (representative d x)) = 0 :=
            congrArg (fun g => g ⟨x, mem⟩) h
          exact sub_eq_zero.mp diff
    have relativeValue (x : Station n) : read f (d.toFun x) = read f x := by
      rw [toPivot (d.toFun x), toPivot x, ← representative_eq_of_orbit d
        (show SameOrbit d x (d.toFun x) from ⟨1, rfl⟩)]
    have finalValue (x : Station n) : read f (p.toFun x) = read f x := by
      rw [← original_of_relative I p x]
      exact (readOrbit f (show SameOrbit I.original (d.toFun x)
        (I.original.toFun (d.toFun x)) from ⟨1, rfl⟩)).symm.trans (relativeValue x)
    obtain ⟨mixedStation, hmix⟩ := mixed_station_of_count mixed
    have allZero (x : Station n) : read f x = 0 := by
      obtain ⟨y, hy, eq⟩ := mixed_station_in_each_ring hmix (I.ring x)
      exact (value_on_orbit (read f) finalValue ((repair.2.2.2 y x).mpr eq)).trans (readMixed f y hy)
    funext x
    have repEq : rOrig x.val = x.val := by
      apply (cycleRep_unique (Finset.mem_filter.mp x.property).2.1
        (representative_least I.original _) (representative_orbit I.original x.val)).symm
    simpa only [read, repEq, Pi.zero_apply, dite_eq_left x.property] using allZero x.val
  have injective : Function.Injective measurements := by
    intro a b eq
    exact sub_eq_zero.mp (zero (a - b) (by rw [map_sub, eq, sub_self]))
  have dim := LinearMap.finrank_le_finrank_of_injective injective
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at dim
  have monoCard : mono.card = monoCount I := by
    rw [monoCount, count_eq_card_filter]
  have swaps := relative_cycles_budget repair
  change n ≤ moves.length + (orbitReps d).card at swaps
  omega

theorem mixed_swaps_lower {n : Nat} {I : Instance n} {p : Perm n}
    {moves : List (Swap n)} (repair : Repair I moves p) (mixed : 0 < mixedCount I) :
    monoCount I + boundaryPairs I + (boundaryPairs I - mixedCount I) % 2 ≤ moves.length := by
  have base := mixed_swap_base repair mixed
  have parity := repair_swap_parity repair
  have ordered := mixed_count_le_boundaryPairs I
  omega

theorem unmixedPins_necessary {n : Nat} {I : Instance n}
    (feasible : Feasible I) : UnmixedPins I := by
  classical
  obtain ⟨moves, p, repair⟩ := feasible
  intro x hx h
  unfold ringCount at h
  rw [count_eq_card_filter] at h
  let ringReps := Finset.univ.filter fun y =>
    CycleRep I.original y ∧ ¬ Mixed I y ∧ I.ring y = I.ring x
  have more : ({x} : Finset (Station n)).card < ringReps.card := by simpa [ringReps] using h
  obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  have hz' := (Finset.mem_filter.mp hz).2
  exact repair_cycle_editable repair hz'.2.2.symm
    (fun orbit => hzx (Finset.mem_singleton.mpr (cycleRep_unique hx hz'.1 orbit).symm))

private theorem changed_slots_cover {n : Nat} {I : Instance n} {moves : List (Swap n)}
    {p : Perm n} (repair : Repair I moves p) (reps : Finset (Station n))
    (monoReps : ∀ x ∈ reps, CycleRep I.original x ∧ ¬ Mixed I x)
    (escape : ∀ x ∈ reps, ∃ z, I.ring x = I.ring z ∧ ¬ SameOrbit I.original x z) :
    count (Boundary I) + reps.card ≤ changed I p := by
  classical
  have hselect (x : Station n) (hx : x ∈ reps) :
      ∃ y, SameOrbit I.original x y ∧ p.toFun y ≠ I.original.toFun y := by
    obtain ⟨z, ringEq, outside⟩ := escape x hx
    exact repair_cycle_escape repair ringEq outside
  let select (x : Station n) : Station n :=
    if hx : x ∈ reps then Classical.choose (hselect x hx) else x
  have selected (x : Station n) (hx : x ∈ reps) :
      SameOrbit I.original x (select x) ∧ p.toFun (select x) ≠ I.original.toFun (select x) := by
    simpa only [select, dite_eq_left hx] using Classical.choose_spec (hselect x hx)
  have injective : (reps : Set (Station n)).InjOn select := by
    intro x hx y hy same
    have hyOrbit := (selected y hy).1
    rw [← same] at hyOrbit
    exact cycleRep_unique (monoReps x hx).1 (monoReps y hy).1
      (sameOrbit_transitive I.original (selected x hx).1
        (sameOrbit_symmetric I.original hyOrbit))
  let boundaries := Finset.univ.filter (Boundary I)
  have separate : Disjoint boundaries (reps.image select) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have boundary := (Finset.mem_filter.mp hy).2
    have hxy := (selected x hx).1
    have hstep : SameOrbit I.original (select x) (I.original.toFun (select x)) := ⟨1, rfl⟩
    have mono := (monoReps x hx).2
    have ringEq : I.ring x = I.ring (select x) := by
      by_contra h
      exact mono ⟨_, hxy, h⟩
    exact mono ⟨_, sameOrbit_transitive I.original hxy hstep, ringEq.trans_ne boundary⟩
  have contained : boundaries ∪ reps.image select ⊆
      Finset.univ.filter (fun x => p.toFun x ≠ I.original.toFun x) := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hy with hb | hs
    · exact repair_boundary_changed repair (Finset.mem_filter.mp hb).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      exact (selected x hx).2
  have hcard := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint separate, Finset.card_image_of_injOn injective] at hcard
  simpa only [changed, count_eq_card_filter, boundaries] using hcard

private theorem boundary_counts {n : Nat} (I : Instance n) :
    count (Boundary I) = 2 * boundaryPairs I ∧
    count (fun x => Boundary I x ∧ I.ring x = Ring.B) = boundaryPairs I := by
  classical
  let same := Finset.univ.filter fun x => I.ring x = Ring.A ∧ I.ring (I.original.toFun x) = Ring.A
  let ab := Finset.univ.filter fun x => I.ring x = Ring.A ∧ I.ring (I.original.toFun x) = Ring.B
  let ba := Finset.univ.filter fun x => I.ring x = Ring.B ∧ I.ring (I.original.toFun x) = Ring.A
  let startsA := Finset.univ.filter fun x => I.ring x = Ring.A
  let endsA := Finset.univ.filter fun x => I.ring (I.original.toFun x) = Ring.A
  have agree : endsA.card = startsA.card := by
    apply Finset.card_bijective I.original.toFun (toEquiv I.original).bijective
    intro x
    simp [endsA, startsA]
  have startSplit : startsA = same ∪ ab := by
    ext x
    cases h : I.ring (I.original.toFun x) <;> simp [startsA, same, ab, h]
  have endSplit : endsA = same ∪ ba := by
    ext x
    cases h : I.ring x <;> simp [endsA, same, ba, h]
  have startDisj : Disjoint same ab := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h₁ := (Finset.mem_filter.mp hx).2.2
    have h₂ := (Finset.mem_filter.mp hy).2.2
    simp [h₁] at h₂
  have endDisj : Disjoint same ba := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h₁ := (Finset.mem_filter.mp hx).2.1
    have h₂ := (Finset.mem_filter.mp hy).2.1
    simp [h₁] at h₂
  have crossDisj : Disjoint ab ba := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h₁ := (Finset.mem_filter.mp hx).2.1
    have h₂ := (Finset.mem_filter.mp hy).2.1
    simp [h₁] at h₂
  have cross : Finset.univ.filter (Boundary I) = ab ∪ ba := by
    ext x
    cases h : I.ring x <;> cases h' : I.ring (I.original.toFun x) <;>
      simp [Boundary, ab, ba, h, h']
  have crossA : Finset.univ.filter (fun x => Boundary I x ∧ I.ring x = Ring.A) = ab := by
    ext x
    simp only [ab, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : I.ring x <;> cases h' : I.ring (I.original.toFun x) <;>
      simp [Boundary, h, h']
  have crossB : Finset.univ.filter (fun x => Boundary I x ∧ I.ring x = Ring.B) = ba := by
    ext x
    simp only [ba, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : I.ring x <;> cases h' : I.ring (I.original.toFun x) <;>
      simp [Boundary, h, h']
  rw [endSplit, startSplit, Finset.card_union_of_disjoint startDisj,
    Finset.card_union_of_disjoint endDisj] at agree
  simp only [boundaryPairs, count_eq_card_filter, cross, crossA, crossB,
    Finset.card_union_of_disjoint crossDisj]
  omega

private theorem boundary_count {n : Nat} (I : Instance n) :
    count (Boundary I) = 2 * boundaryPairs I := (boundary_counts I).1

theorem mixed_changed_lower {n : Nat} {I : Instance n} {moves : List (Swap n)}
    {p : Perm n} (repair : Repair I moves p) (mixed : 0 < mixedCount I) :
    2 * boundaryPairs I + monoCount I ≤ changed I p := by
  classical
  obtain ⟨w, hw⟩ := mixed_station_of_count mixed
  let reps := Finset.univ.filter fun x => CycleRep I.original x ∧ ¬ Mixed I x
  have monoReps (x : Station n) (hx : x ∈ reps) : CycleRep I.original x ∧ ¬ Mixed I x :=
    (Finset.mem_filter.mp hx).2
  have escape (x : Station n) (hx : x ∈ reps) :
      ∃ z, I.ring x = I.ring z ∧ ¬ SameOrbit I.original x z := by
    obtain ⟨z, hz, eq⟩ := mixed_station_in_each_ring hw (I.ring x)
    exact ⟨z, eq.symm, fun h => (monoReps x hx).2 (mixed_of_sameOrbit h eq.symm hz)⟩
  have lower := changed_slots_cover repair reps monoReps escape
  simpa only [monoCount, count_eq_card_filter, ← boundary_count I, reps] using lower

theorem unmixed_changed_lower {n : Nat} {I : Instance n} {moves : List (Swap n)}
    {p : Perm n} (repair : Repair I moves p) :
    mergeSlots (ringCount I Ring.A) + mergeSlots (ringCount I Ring.B) ≤ changed I p := by
  classical
  let allReps (a : Ring) := Finset.univ.filter fun x =>
    CycleRep I.original x ∧ ¬ Mixed I x ∧ I.ring x = a
  have cardReps (a : Ring) : (allReps a).card = ringCount I a :=
    (count_eq_card_filter _).symm
  let active (a : Ring) := if 1 < ringCount I a then allReps a else ∅
  have cardActive (a : Ring) : (active a).card = mergeSlots (ringCount I a) := by
    by_cases h : 1 < ringCount I a <;> simp [active, mergeSlots, h, cardReps]
  have memActive {a : Ring} {x : Station n} (hx : x ∈ active a) :
      1 < ringCount I a ∧ x ∈ allReps a := by
    by_cases h : 1 < ringCount I a <;> simp_all [active]
  let reps := active Ring.A ∪ active Ring.B
  have sep : Disjoint (active Ring.A) (active Ring.B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hA := (Finset.mem_filter.mp (memActive hx).2).2.2.2
    have hB := (Finset.mem_filter.mp (memActive hy).2).2.2.2
    simp [hA] at hB
  have member (x : Station n) (hx : x ∈ reps) :
      ∃ a, 1 < ringCount I a ∧ x ∈ allReps a := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨Ring.A, memActive h⟩
    · exact ⟨Ring.B, memActive h⟩
  have monoReps (x : Station n) (hx : x ∈ reps) : CycleRep I.original x ∧ ¬ Mixed I x := by
    obtain ⟨a, _, h⟩ := member x hx
    exact ⟨(Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2.1⟩
  have escape (x : Station n) (hx : x ∈ reps) :
      ∃ z, I.ring x = I.ring z ∧ ¬ SameOrbit I.original x z := by
    obtain ⟨a, more, hxa⟩ := member x hx
    have hcard : ({x} : Finset (Station n)).card < (allReps a).card := by simpa [cardReps]
    obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hz' := (Finset.mem_filter.mp hz).2
    refine ⟨z, (Finset.mem_filter.mp hxa).2.2.2.trans hz'.2.2.symm, fun orbit => ?_⟩
    exact hzx (Finset.mem_singleton.mpr (cycleRep_unique (monoReps x hx).1 hz'.1 orbit).symm)
  have lower := changed_slots_cover repair reps monoReps escape
  have cardAll : reps.card = mergeSlots (ringCount I Ring.A) + mergeSlots (ringCount I Ring.B) := by
    rw [show reps = active Ring.A ∪ active Ring.B from rfl, Finset.card_union_of_disjoint sep,
      cardActive, cardActive]
  omega

private noncomputable def originalLabel {n : Nat} (I : Instance n) (x : Station n) : Station n :=
  (representative I.original x).val

private theorem originalLabel_iff {n : Nat} (I : Instance n) (x y : Station n) :
    SameOrbit I.original x y ↔ originalLabel I x = originalLabel I y := by
  constructor
  · intro h
    exact congrArg Subtype.val (representative_eq_of_orbit I.original h)
  · intro eq
    have hy := representative_orbit I.original y
    change SameOrbit I.original y (originalLabel I y) at hy
    rw [← eq] at hy
    exact sameOrbit_transitive I.original (representative_orbit I.original x)
      (sameOrbit_symmetric I.original hy)

private theorem noMixedRep {n : Nat} (I : Instance n) (unmixed : mixedCount I = 0)
    {x : Station n} (rep : CycleRep I.original x) : ¬ Mixed I x := by
  classical
  intro hx
  have pos : 0 < mixedCount I := by
    rw [mixedCount, count_eq_card_filter]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rep, hx⟩⟩
  omega

private theorem originalLabel_ring {n : Nat} (I : Instance n) (unmixed : mixedCount I = 0)
    (x : Station n) : I.ring (originalLabel I x) = I.ring x := by
  by_contra different
  exact noMixedRep I unmixed (representative_least I.original _)
    ⟨x, sameOrbit_symmetric I.original (representative_orbit I.original x), different⟩

private structure RingPlan {n : Nat} (I : Instance n) (a : Ring) where
  anchor : Station n
  tail : List (Station n)
  covers : ∀ x, originalLabel I x ∈ (anchor :: tail).map (originalLabel I) ↔ I.ring x = a
  distinct : ((anchor :: tail).map (originalLabel I)).Nodup
  length : tail.length + 1 = ringCount I a
  editable : tail ≠ [] → ∀ x ∈ anchor :: tail, I.editable x = true

private theorem ringPlan_exists {n : Nat} (I : Instance n) (unmixed : mixedCount I = 0)
    (pins : UnmixedPins I) (a : Ring) : Nonempty (RingPlan I a) := by
  classical
  let reps := Finset.univ.filter fun x => CycleRep I.original x ∧ ¬ Mixed I x ∧ I.ring x = a
  have card : reps.card = ringCount I a := by rw [ringCount, count_eq_card_filter]
  have chooseSlot (x : (↑reps : Type)) (h : 1 < ringCount I a) :
      ∃ y, SameOrbit I.original x.val y ∧ I.editable y = true := by
    obtain ⟨rep, _, hr⟩ := (Finset.mem_filter.mp x.property).2
    exact pins x.val rep (hr ▸ h)
  let select (x : (↑reps : Type)) : Station n :=
    if h : 1 < ringCount I a then Classical.choose (chooseSlot x h) else x.val
  have stays (x : (↑reps : Type)) : SameOrbit I.original x.val (select x) := by
    by_cases h : 1 < ringCount I a
    · simpa only [select, dite_eq_left h] using (Classical.choose_spec (chooseSlot x h)).1
    · simpa only [select, dite_eq_right h] using (show SameOrbit I.original x.val x.val from ⟨0, rfl⟩)
  have selection (x : (↑reps : Type)) : originalLabel I (select x) = x.val := by
    apply (cycleRep_unique (Finset.mem_filter.mp x.property).2.1 (representative_least I.original _)
      (sameOrbit_transitive I.original (stays x) (representative_orbit I.original (select x)))).symm
  let indices := reps.attach.toList
  let slots := indices.map select
  have len : slots.length = ringCount I a := by simp [slots, indices, card]
  have cover (x : Station n) : originalLabel I x ∈ slots.map (originalLabel I) ↔ I.ring x = a := by
    have rep (y : Station n) : y ∈ slots.map (originalLabel I) ↔ y ∈ reps := by
      simp only [slots, List.map_map, List.mem_map, Function.comp_apply, selection, indices,
        Finset.mem_toList, Finset.mem_attach, true_and]
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    rw [rep]
    simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and]
    have least := representative_least I.original (representative I.original x)
    exact ⟨fun h => (originalLabel_ring I unmixed x).symm.trans h.2.2,
      fun h => ⟨least, noMixedRep I unmixed least, (originalLabel_ring I unmixed x).trans h⟩⟩
  have distinctSlots : (slots.map (originalLabel I)).Nodup := by
    rw [show slots.map (originalLabel I) = indices.map Subtype.val from by
      rw [List.map_map]
      congr 1
      funext x
      exact selection x]
    exact (Finset.nodup_toList _).map Subtype.val_injective
  have editors (h : 1 < ringCount I a) (x : Station n) (hx : x ∈ slots) : I.editable x = true := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simpa only [select, dite_eq_left h] using (Classical.choose_spec (chooseSlot i h)).2
  cases hslots : slots with
  | nil =>
    have pos := unmixed_ring_count_pos I unmixed a
    simp [hslots] at len
    omega
  | cons anchor tail =>
    rw [hslots] at len cover distinctSlots
    refine ⟨⟨anchor, tail, cover, distinctSlots, len, fun hn x hx => ?_⟩⟩
    have positive : 0 < tail.length := List.length_pos_iff.mpr hn
    exact editors (by simp only [List.length_cons] at len; omega) x (hslots ▸ hx)

private theorem RingPlan.anchor_ring {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a) :
    I.ring plan.anchor = a := (plan.covers _).mp (by simp)

private theorem RingPlan.tail_ring {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a)
    {x : Station n} (h : x ∈ plan.tail) : I.ring x = a :=
  (plan.covers _).mp (List.mem_map.mpr ⟨x, List.mem_cons_of_mem _ h, rfl⟩)

private theorem RingPlan.after_label {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a)
    (x : Station n) :
    starLabel (originalLabel I plan.anchor) (plan.tail.map (originalLabel I)) (originalLabel I x) =
      if I.ring x = a then originalLabel I plan.anchor else originalLabel I x := by
  by_cases eq : I.ring x = a
  · have member := (plan.covers x).mpr eq
    rcases List.mem_cons.mp member with atAnchor | atTail
    · simp [starLabel, atAnchor, eq]
    · simp [starLabel, atTail, eq]
  · have notTail : originalLabel I x ∉ plan.tail.map (originalLabel I) :=
      fun mem => eq ((plan.covers x).mp (List.mem_cons_of_mem _ mem))
    simp [starLabel, notTail, eq]

private def RingPlan.moves {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a) :
    List (Swap n) := plan.tail.map fun x => (plan.anchor, x)

private def RingPlan.slots {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a) :
    Finset (Station n) :=
  if plan.tail = [] then ∅ else (plan.anchor :: plan.tail).toFinset

private theorem RingPlan.legal {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a) :
    Legal I plan.moves := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  have tailNe : plan.tail ≠ [] := fun h => by simp [h] at hx
  have notAnchor := (List.nodup_cons.mp plan.distinct).1
  exact ⟨fun eq => notAnchor (List.mem_map.mpr ⟨x, hx, congrArg (originalLabel I) eq.symm⟩),
    plan.editable tailNe _ (by simp), plan.editable tailNe _ (List.mem_cons_of_mem _ hx)⟩

private theorem RingPlan.slots_card {n : Nat} {I : Instance n} {a : Ring} (plan : RingPlan I a) :
    plan.slots.card = mergeSlots (ringCount I a) := by
  have len := plan.length
  by_cases empty : plan.tail = []
  · simp [empty] at len
    simp [RingPlan.slots, empty, mergeSlots, ← len]
  · have positive := List.length_pos_iff.mpr empty
    have more : 1 < ringCount I a := by omega
    have nodup : (plan.anchor :: plan.tail).Nodup := plan.distinct.of_map _
    rw [RingPlan.slots, ite_eq_right empty, mergeSlots, ite_eq_left more,
      List.toFinset_card_of_nodup nodup]
    exact len

private theorem RingPlan.touched_mem_slots {n : Nat} {I : Instance n} {a : Ring}
    (plan : RingPlan I a) {x : Station n} (h : Touched plan.moves x) : x ∈ plan.slots := by
  obtain ⟨s, hs, eq⟩ := h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
  have tailNe : plan.tail ≠ [] := fun h => by simp [h] at hy
  simp only [RingPlan.slots, ite_eq_right tailNe, List.mem_toFinset, List.mem_cons]
  rcases eq with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa only [h] using hy)

private theorem endpoint_changed_exact {n : Nat} {I : Instance n} {p : Perm n}
    {moves : List (Swap n)} (repair : Repair I moves p) (slots : Finset (Station n))
    (contained : ∀ x, Touched moves x → x ∈ slots)
    (enough : slots.card ≤ changed I p) :
    changed I p = slots.card ∧ ∀ x, Touched moves x ↔ p.toFun x ≠ I.original.toFun x := by
  classical
  let changedSet := Finset.univ.filter fun x => p.toFun x ≠ I.original.toFun x
  have cardEq : changedSet.card = changed I p := (count_eq_card_filter _).symm
  have included : changedSet ⊆ slots := by
    intro x hx
    apply contained x
    by_contra untouched
    exact (Finset.mem_filter.mp hx).2 ((repair.2.1 x).trans (unchanged_of_untouched I moves x untouched))
  have eq : changedSet = slots := Finset.eq_of_subset_of_card_le included (cardEq ▸ enough)
  refine ⟨cardEq.symm.trans (congrArg Finset.card eq), fun x => ⟨?_, ?_⟩⟩
  · intro h
    exact (Finset.mem_filter.mp (eq ▸ contained x h : x ∈ changedSet)).2
  · intro h
    by_contra untouched
    exact h ((repair.2.1 x).trans (unchanged_of_untouched I moves x untouched))

theorem unmixed_optimal_of_pins {n : Nat} {I : Instance n} (unmixed : mixedCount I = 0)
    (pins : UnmixedPins I) :
    Optimal I ((ringCount I Ring.A - 1) + (ringCount I Ring.B - 1))
      (mergeSlots (ringCount I Ring.A) + mergeSlots (ringCount I Ring.B)) := by
  classical
  refine ⟨fun _ _ h => ⟨unmixed_swaps_lower h unmixed, unmixed_changed_lower h⟩, ?_⟩
  obtain ⟨a⟩ := ringPlan_exists I unmixed pins Ring.A
  obtain ⟨b⟩ := ringPlan_exists I unmixed pins Ring.B
  let first := starEnd I.original a.anchor a.tail
  let final := starEnd first b.anchor b.tail
  let moves := a.moves ++ b.moves
  let afterA (x : Station n) :=
    starLabel (originalLabel I a.anchor) (a.tail.map (originalLabel I)) (originalLabel I x)
  have firstOrbits (x y : Station n) : SameOrbit first x y ↔ afterA x = afterA y :=
    star_orbits I.original a.anchor a.tail (originalLabel I) (originalLabel_iff I) a.distinct x y
  have unchangedB (x : Station n) (h : I.ring x = Ring.B) : afterA x = originalLabel I x := by
    exact (a.after_label x).trans (by simp [h])
  have bLabels : b.tail.map afterA = b.tail.map (originalLabel I) := by
    apply List.map_congr_left
    exact fun x hx => unchangedB x (b.tail_ring hx)
  have bAnchor : afterA b.anchor = originalLabel I b.anchor := unchangedB _ b.anchor_ring
  have bDistinct : (afterA b.anchor :: b.tail.map afterA).Nodup := by
    rw [bAnchor, bLabels]
    exact b.distinct
  have endLabel (x : Station n) :
      starLabel (afterA b.anchor) (b.tail.map afterA) (afterA x) =
        if I.ring x = Ring.A then originalLabel I a.anchor else originalLabel I b.anchor := by
    rw [bAnchor, bLabels]
    cases h : I.ring x
    · have noB : originalLabel I a.anchor ∉ b.tail.map (originalLabel I) := by
        intro hx
        have wrong := (b.covers a.anchor).mp (List.mem_cons_of_mem _ hx)
        exact Ring.noConfusion (a.anchor_ring.symm.trans wrong)
      rw [show afterA x = originalLabel I a.anchor from (a.after_label x).trans (by simp [h])]
      simp [starLabel, noB]
    · rw [unchangedB x h, b.after_label]
      simp [h]
  have target : Target I final := by
    intro x y
    rw [star_orbits first b.anchor b.tail afterA firstOrbits bDistinct, endLabel, endLabel]
    have anchors : originalLabel I a.anchor ≠ originalLabel I b.anchor := by
      intro eq
      have eqRing := congrArg I.ring eq
      rw [originalLabel_ring I unmixed, originalLabel_ring I unmixed, a.anchor_ring, b.anchor_ring] at eqRing
      exact Ring.noConfusion eqRing
    cases hx : I.ring x <;> cases hy : I.ring y <;> simp [anchors, Ne.symm anchors]
  have legal : Legal I moves := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact a.legal s hs
    · exact b.legal s hs
  have endpoint (x : Station n) : final.toFun x = replay I moves x := by
    change (starEnd first b.anchor b.tail).toFun x = _
    rw [star_replays]
    unfold replay moves
    rw [List.foldl_append]
    have firstEq : first.toFun =
        a.moves.foldl (fun successor swap y => successor (exchange swap y)) I.original.toFun := by
      funext y
      exact star_replays I.original a.anchor a.tail y
    rw [firstEq]
    rfl
  have repair : Repair I moves final :=
    ⟨legal, endpoint, fun x hx => (endpoint x).trans (legalReplay_protected legal hx), target⟩
  have len : moves.length = (ringCount I Ring.A - 1) + (ringCount I Ring.B - 1) := by
    have ha := a.length
    have hb := b.length
    change (a.moves ++ b.moves).length = _
    simp only [RingPlan.moves, List.length_append, List.length_map]
    omega
  let slots := a.slots ∪ b.slots
  have contained (x : Station n) (h : Touched moves x) : x ∈ slots := by
    obtain ⟨s, hs, he⟩ := h
    rcases List.mem_append.mp hs with hs | hs
    · exact Finset.mem_union_left _ (a.touched_mem_slots ⟨s, hs, he⟩)
    · exact Finset.mem_union_right _ (b.touched_mem_slots ⟨s, hs, he⟩)
  have cardLe : slots.card ≤ mergeSlots (ringCount I Ring.A) + mergeSlots (ringCount I Ring.B) := by
    calc
      slots.card ≤ a.slots.card + b.slots.card := Finset.card_union_le _ _
      _ = _ := congrArg₂ (· + ·) a.slots_card b.slots_card
  obtain ⟨distance, exactTouched⟩ :=
    endpoint_changed_exact repair slots contained (cardLe.trans (unmixed_changed_lower repair))
  exact ⟨moves, final, repair, len, le_antisymm (distance.trans_le cardLe)
    (unmixed_changed_lower repair), exactTouched⟩

theorem unmixed_feasible_iff {n : Nat} {I : Instance n} (unmixed : mixedCount I = 0) :
    Feasible I ↔ UnmixedPins I := by
  refine ⟨unmixedPins_necessary, fun pins => ?_⟩
  obtain ⟨moves, p, repair, _⟩ := (unmixed_optimal_of_pins unmixed pins).2
  exact ⟨moves, p, repair⟩

private theorem boundary_matching_target {n : Nat} (I : Instance n) :
    ∃ p : Perm n, (∀ x, I.ring (p.toFun x) = I.ring x) ∧
      ∀ x, ¬ Boundary I x → p.toFun x = I.original.toFun x := by
  classical
  let a := Finset.univ.filter fun x => Boundary I x ∧ I.ring x = Ring.A
  let b := Finset.univ.filter fun x => Boundary I x ∧ I.ring x = Ring.B
  have balance : a.card = b.card := by
    have eq := (boundary_counts I).2
    rw [boundaryPairs, count_eq_card_filter, count_eq_card_filter] at eq
    exact eq.symm
  let mate := Finset.equivOfCardEq balance
  have aMem (x : Station n) : x ∈ a ↔ Boundary I x ∧ I.ring x = Ring.A := by simp [a]
  have bMem (x : Station n) : x ∈ b ↔ Boundary I x ∧ I.ring x = Ring.B := by simp [b]
  have noShared (x : Station n) (ha : x ∈ a) (hb : x ∈ b) : False :=
    Ring.noConfusion (((aMem x).mp ha).2.symm.trans ((bMem x).mp hb).2)
  let paired (x : Station n) :=
    if ha : x ∈ a then (mate ⟨x, ha⟩).val
    else if hb : x ∈ b then (mate.symm ⟨x, hb⟩).val
    else x
  have onA (x : Station n) (ha : x ∈ a) : paired x = (mate ⟨x, ha⟩).val := by
    simp only [paired, dite_eq_left ha]
  have onB (x : Station n) (hb : x ∈ b) : paired x = (mate.symm ⟨x, hb⟩).val := by
    simp only [paired, dite_eq_right (fun ha => noShared x ha hb), dite_eq_left hb]
  have onOther (x : Station n) (ha : x ∉ a) (hb : x ∉ b) : paired x = x := by
    simp only [paired, dite_eq_right ha, dite_eq_right hb]
  have involutive (x : Station n) : paired (paired x) = x := by
    by_cases ha : x ∈ a
    · rw [onA x ha, onB _ (mate ⟨x, ha⟩).property]
      exact congrArg Subtype.val (mate.symm_apply_apply ⟨x, ha⟩)
    · by_cases hb : x ∈ b
      · rw [onB x hb, onA _ (mate.symm ⟨x, hb⟩).property]
        exact congrArg Subtype.val (mate.apply_symm_apply ⟨x, hb⟩)
      · rw [onOther x ha hb, onOther x ha hb]
  let p : Perm n := ofEquiv (toEquiv I.original * ⟨paired, paired, involutive, involutive⟩)
  have direction (x : Station n) (h : Boundary I x) :
      (I.ring x = Ring.A → I.ring (I.original.toFun x) = Ring.B) ∧
      (I.ring x = Ring.B → I.ring (I.original.toFun x) = Ring.A) := by
    cases h₁ : I.ring x <;> cases h₂ : I.ring (I.original.toFun x) <;>
      simp_all [Boundary]
  refine ⟨p, ?_, ?_⟩
  · intro x
    change I.ring (I.original.toFun (paired x)) = I.ring x
    by_cases ha : x ∈ a
    · have hb := (bMem _).mp (mate ⟨x, ha⟩).property
      rw [onA x ha, (aMem x).mp ha |>.2]
      exact (direction _ hb.1).2 hb.2
    · by_cases hb : x ∈ b
      · have ha' := (aMem _).mp (mate.symm ⟨x, hb⟩).property
        rw [onB x hb, (bMem x).mp hb |>.2]
        exact (direction _ ha'.1).1 ha'.2
      · rw [onOther x ha hb]
        apply Eq.symm
        by_contra cross
        cases hr : I.ring x
        · exact ha ((aMem x).mpr ⟨cross, hr⟩)
        · exact hb ((bMem x).mpr ⟨cross, hr⟩)
  · intro x safe
    change I.original.toFun (paired x) = I.original.toFun x
    rw [onOther x (fun ha => safe ((aMem x).mp ha).1) (fun hb => safe ((bMem x).mp hb).1)]

private def intermediate {n : Nat} (I : Instance n) (p : Perm n) : Instance n :=
  ⟨p, I.ring, I.editable, I.hasA, I.hasB⟩

private theorem finish_boundary_repair {n : Nat} {I : Instance n} (pins : MixedPins I)
    (middle : Perm n) (preservesRing : ∀ x, I.ring (middle.toFun x) = I.ring x)
    (middleFixed : ∀ x, ¬ Boundary I x → middle.toFun x = I.original.toFun x) :
    ∃ (moves : List (Swap n)) (p : Perm n), Legal I moves ∧ Target I p ∧
      (∀ x, p.toFun x = replay (intermediate I middle) moves x) ∧
      (∀ x, I.editable x = false → p.toFun x = I.original.toFun x) ∧
      changed I p ≤ 2 * boundaryPairs I + monoCount I ∧
      moves.length = (ringCount (intermediate I middle) Ring.A - 1) +
        (ringCount (intermediate I middle) Ring.B - 1) := by
  classical
  let mono := Finset.univ.filter fun x => CycleRep I.original x ∧ ¬ Mixed I x
  let boundaries := Finset.univ.filter (Boundary I)
  have chosen (x : (↑mono : Type)) : CycleEditable I x.val :=
    pins.2 _ (Finset.mem_filter.mp x.property).2.1 (Finset.mem_filter.mp x.property).2.2
  let slot (x : (↑mono : Type)) := Classical.choose (chosen x)
  let allowed := boundaries ∪ (Finset.univ.image slot)
  have allowedEditable (x : Station n) (hx : x ∈ allowed) : I.editable x = true := by
    rcases Finset.mem_union.mp hx with bound | member
    · exact pins.1 x (Finset.mem_filter.mp bound).2
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp member
      exact (Classical.choose_spec (chosen y)).2
  let J : Instance n := ⟨middle, I.ring, fun x => decide (x ∈ allowed), I.hasA, I.hasB⟩
  have noMix (x : Station n) : ¬ Mixed J x := by
    rintro ⟨y, orbit, wrong⟩
    exact wrong (value_on_orbit I.ring preservesRing orbit).symm
  have unmixed : mixedCount J = 0 := by
    rw [mixedCount, count_eq_card_filter]
    simp [noMix]
  have nextPins : UnmixedPins J := by
    intro x _ _
    by_contra noEditable
    have pinAt (y : Station n) (orbit : SameOrbit middle x y) : ¬ Boundary I y := by
      intro boundary
      exact noEditable ⟨y, orbit, decide_eq_true (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, boundary⟩))⟩
    have same (k : Nat) : stepPower middle.toFun k x = stepPower I.original.toFun k x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change middle.toFun (stepPower middle.toFun k x) =
          I.original.toFun (stepPower I.original.toFun k x)
        rw [middleFixed _ (pinAt _ ⟨k, rfl⟩), ih]
    have toMiddle {y : Station n} (h : SameOrbit I.original x y) : SameOrbit middle x y := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, (same k).trans hk⟩
    have monoX : ¬ Mixed I x := by
      rintro ⟨y, orbit, wrong⟩
      exact wrong (value_on_orbit I.ring preservesRing (toMiddle orbit)).symm
    obtain ⟨rep, hr, least⟩ := cycleRep_exists I.original x
    have repMono : ¬ Mixed I rep := mt (mixed_invariant hr).mpr monoX
    let r : (↑mono : Type) := ⟨rep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, least, repMono⟩⟩
    have hy : SameOrbit I.original rep (slot r) := (Classical.choose_spec (chosen r)).1
    have allowedSlot : slot r ∈ allowed :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    exact noEditable ⟨slot r, toMiddle (sameOrbit_transitive I.original hr hy),
      decide_eq_true allowedSlot⟩
  obtain ⟨moves, final, result, steps, _, _⟩ :=
    (unmixed_optimal_of_pins unmixed nextPins).2
  have outside (x : Station n) (hx : x ∉ allowed) : final.toFun x = I.original.toFun x :=
    (result.2.2.1 x (decide_eq_false hx)).trans
      (middleFixed x (fun h => hx (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
  have distance : changed I final ≤ allowed.card := by
    rw [changed, count_eq_card_filter]
    exact Finset.card_le_card (fun x hx => by
      by_contra h
      exact (Finset.mem_filter.mp hx).2 (outside x h))
  have cardAllowed : allowed.card ≤ 2 * boundaryPairs I + monoCount I := by
    have cardBoundaries : boundaries.card = 2 * boundaryPairs I := by
      rw [← boundary_count, count_eq_card_filter]
    have cardMono : mono.card = monoCount I := by rw [monoCount, count_eq_card_filter]
    calc
      allowed.card ≤ boundaries.card + (Finset.univ.image slot).card := Finset.card_union_le _ _
      _ ≤ boundaries.card + (Finset.univ : Finset (↑mono : Type)).card :=
        Nat.add_le_add_left Finset.card_image_le _
      _ = _ := by simp [cardBoundaries, cardMono]
  have legal : Legal I moves := by
    intro s hs
    obtain ⟨distinct, h₁, h₂⟩ := result.1 s hs
    exact ⟨distinct, allowedEditable s.1 (of_decide_eq_true h₁),
      allowedEditable s.2 (of_decide_eq_true h₂)⟩
  exact ⟨moves, final, legal, result.2.2.2, result.2.1, fun x hx => outside x (fun h =>
    Bool.noConfusion (hx.symm.trans (allowedEditable x h))), distance.trans cardAllowed, steps⟩

private theorem mixed_target_changed_upper {n : Nat} {I : Instance n} (pins : MixedPins I) :
    ∃ p : Perm n, Target I p ∧ (∀ x, I.editable x = false → p.toFun x = I.original.toFun x) ∧
      changed I p ≤ 2 * boundaryPairs I + monoCount I := by
  obtain ⟨middle, preserves, fixed⟩ := boundary_matching_target I
  obtain ⟨_, p, _, target, _, protectedSlots, bound, _⟩ :=
    finish_boundary_repair pins middle preserves fixed
  exact ⟨p, target, protectedSlots, bound⟩

theorem mixed_feasible_of_pins {n : Nat} {I : Instance n} (pins : MixedPins I) :
    Feasible I := by
  obtain ⟨final, target, saved, _⟩ := mixed_target_changed_upper pins
  obtain ⟨steps, repair, _⟩ := repair_of_protected_target saved target
  exact ⟨steps, final, repair⟩

theorem mixed_feasible_iff {n : Nat} {I : Instance n} (mixed : 0 < mixedCount I) :
    Feasible I ↔ MixedPins I :=
  ⟨mixedPins_necessary mixed, mixed_feasible_of_pins⟩

theorem mixed_changed_attained {n : Nat} {I : Instance n} (mixed : 0 < mixedCount I)
    (pins : MixedPins I) :
    ∃ moves p, Repair I moves p ∧ changed I p = 2 * boundaryPairs I + monoCount I ∧
      ∀ x, Touched moves x ↔ p.toFun x ≠ I.original.toFun x := by
  obtain ⟨final, target, saved, upper⟩ := mixed_target_changed_upper pins
  obtain ⟨steps, repair, exactTouched⟩ := repair_of_protected_target saved target
  exact ⟨steps, final, repair, le_antisymm upper (mixed_changed_lower repair mixed), exactTouched⟩

private theorem middle_mono_orbit {n : Nat} {I : Instance n} {p : Perm n}
    (fixed : ∀ x, ¬ Boundary I x → p.toFun x = I.original.toFun x)
    {x : Station n} (mono : ¬ Mixed I x) (y : Station n) :
    SameOrbit p x y ↔ SameOrbit I.original x y := by
  have same (k : Nat) : stepPower p.toFun k x = stepPower I.original.toFun k x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change p.toFun (stepPower p.toFun k x) = I.original.toFun (stepPower I.original.toFun k x)
      rw [ih, fixed]
      intro boundary
      have hm : Mixed I (stepPower I.original.toFun k x) := ⟨_, ⟨1, rfl⟩, boundary⟩
      exact mono ((mixed_invariant (show SameOrbit I.original x
        (stepPower I.original.toFun k x) from ⟨k, rfl⟩)).mpr hm)
  exact ⟨fun ⟨k, h⟩ => ⟨k, (same k).symm.trans h⟩,
    fun ⟨k, h⟩ => ⟨k, (same k).trans h⟩⟩

private theorem middle_ring_count {n : Nat} {I : Instance n} {p : Perm n}
    (mixed : 0 < mixedCount I)
    (rings : ∀ x, I.ring (p.toFun x) = I.ring x)
    (fixed : ∀ x, ¬ Boundary I x → p.toFun x = I.original.toFun x)
    (joined : ∀ x y, Mixed I x → Mixed I y → I.ring x = I.ring y → SameOrbit p x y)
    (a : Ring) : ringCount (intermediate I p) a = ringCount I a + 1 := by
  classical
  let J := intermediate I p
  have monochromatic (x : Station n) : ¬ Mixed J x := by
    rintro ⟨y, orbit, wrong⟩
    exact wrong (value_on_orbit I.ring rings orbit).symm
  have invariant {x y : Station n} (h : SameOrbit p x y) (hm : Mixed I x) : Mixed I y := by
    by_contra no
    exact no ((mixed_invariant ((middle_mono_orbit fixed no x).mp
      (sameOrbit_symmetric p h))).mpr hm)
  obtain ⟨z, hz⟩ := mixed_station_of_count mixed
  obtain ⟨x, hx, ringX⟩ := mixed_station_in_each_ring hz a
  obtain ⟨y, hy, least⟩ := cycleRep_exists p x
  have ym : Mixed I y := invariant hy hx
  have ringY : I.ring y = a := (value_on_orbit I.ring rings hy).trans ringX
  have exactlyOne : count (fun z => (CycleRep J.original z ∧ ¬ Mixed J z ∧ J.ring z = a) ∧
      Mixed I z) = 1 := by
    rw [count_eq_card_filter]
    have equality : (Finset.univ.filter fun z =>
        (CycleRep J.original z ∧ ¬ Mixed J z ∧ J.ring z = a) ∧ Mixed I z) = {y} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rep, _, rw⟩, wm⟩
        exact cycleRep_unique rep least (joined w y wm ym (rw.trans ringY.symm))
      · rintro rfl
        exact ⟨⟨least, monochromatic _, ringY⟩, ym⟩
    rw [equality, Finset.card_singleton]
  have unchanged : count (fun z => (CycleRep J.original z ∧ ¬ Mixed J z ∧ J.ring z = a) ∧
      ¬ Mixed I z) = ringCount I a := by
    rw [ringCount, count_eq_card_filter, count_eq_card_filter]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have leastEq (h : ¬ Mixed I z) : CycleRep p z ↔ CycleRep I.original z :=
      ⟨fun hp w hw => hp w ((middle_mono_orbit fixed h w).mpr hw),
        fun ho w hw => ho w ((middle_mono_orbit fixed h w).mp hw)⟩
    exact ⟨fun ⟨⟨rep, _, ring⟩, no⟩ => ⟨(leastEq no).mp rep, no, ring⟩,
      fun ⟨rep, no, ring⟩ => ⟨⟨(leastEq no).mpr rep, monochromatic _, ring⟩, no⟩⟩
  rw [ringCount, partition_count _ (Mixed I), exactlyOne, unchanged, Nat.add_comm]

/-- To attain both mixed minima, it suffices to repair the mixed runs at the
prescribed cost on boundary slots alone. The remaining swaps attach the
monochromatic cycles one at a time. -/
theorem mixed_optimal_of_boundary_repair {n : Nat} {I : Instance n}
    (mixed : 0 < mixedCount I) (pins : MixedPins I)
    (middle : Perm n) (initialMoves : List (Swap n))
    (legal : Legal I initialMoves)
    (endpoint : ∀ x, middle.toFun x = replay I initialMoves x)
    (rings : ∀ x, I.ring (middle.toFun x) = I.ring x)
    (fixed : ∀ x, ¬ Boundary I x → middle.toFun x = I.original.toFun x)
    (joined : ∀ x y, Mixed I x → Mixed I y → I.ring x = I.ring y → SameOrbit middle x y)
    (short : initialMoves.length = boundaryPairs I + (boundaryPairs I - mixedCount I) % 2) :
    Optimal I (monoCount I + boundaryPairs I + (boundaryPairs I - mixedCount I) % 2)
      (2 * boundaryPairs I + monoCount I) := by
  refine ⟨fun _ _ h => ⟨mixed_swaps_lower h mixed, mixed_changed_lower h mixed⟩, ?_⟩
  obtain ⟨tail, final, tailLegal, target, tailEndpoint, protectedSlots, upper, tailLength⟩ :=
    finish_boundary_repair pins middle rings fixed
  let moves := initialMoves ++ tail
  have finalLegal : Legal I moves := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact legal s h
    · exact tailLegal s h
  have finalEndpoint (x : Station n) : final.toFun x = replay I moves x := by
    rw [tailEndpoint x, replay, replay, List.foldl_append]
    have mid : middle.toFun = initialMoves.foldl (fun successor swap y => successor (exchange swap y))
        I.original.toFun := funext endpoint
    rw [show (intermediate I middle).original.toFun = middle.toFun from rfl, mid]
  have result : Repair I moves final := ⟨finalLegal, finalEndpoint, protectedSlots, target⟩
  have length : moves.length = monoCount I + boundaryPairs I +
      (boundaryPairs I - mixedCount I) % 2 := by
    change (initialMoves ++ tail).length = _
    rw [List.length_append, short, tailLength,
      middle_ring_count mixed rings fixed joined, middle_ring_count mixed rings fixed joined,
      mono_count_split]
    omega
  have both : changed I final = 2 * boundaryPairs I + monoCount I :=
    le_antisymm upper (mixed_changed_lower result mixed)
  -- Minimum-length factorization at this endpoint touches precisely its changed slots.
  obtain ⟨witness, endRepair, factorLength, exactTouched⟩ :=
    repair_of_protected_target_exact_length protectedSlots target
  have lower := mixed_swaps_lower endRepair mixed
  have compare := relative_cycles_budget result
  rw [card_orbitReps, length] at compare
  have upperLength : witness.length ≤ monoCount I + boundaryPairs I +
      (boundaryPairs I - mixedCount I) % 2 := by omega
  exact ⟨witness, final, endRepair, le_antisymm upperLength lower, both, exactTouched⟩

private noncomputable def compressedBoundaries {n : Nat} (I : Instance n) :
    Equiv.Perm (Subtype (Boundary I)) :=
  RingReturn.compress (toEquiv I.original) (Boundary I)

private theorem compressedBoundary_alternates {n : Nat} (I : Instance n)
    (x : Subtype (Boundary I)) :
    I.ring (compressedBoundaries I x).val = Ring.A ↔ I.ring x.val ≠ Ring.A := by
  have label := RingReturn.label_after_compress (toEquiv I.original) (Boundary I) I.ring
    (fun y nonboundary => (Classical.not_not.mp nonboundary).symm) x
  change I.ring (compressedBoundaries I x).val = I.ring (I.original.toFun x.val) at label
  rw [label]
  have different := x.property
  unfold Boundary at different
  cases h₁ : I.ring x.val <;> cases h₂ : I.ring (I.original.toFun x.val) <;> simp_all

private noncomputable def compressedReturnA {n : Nat} (I : Instance n) :
    Equiv.Perm {x : Subtype (Boundary I) // I.ring x.val = Ring.A} :=
  RingReturn.twoStep (compressedBoundaries I) (fun x => I.ring x.val = Ring.A)
    (compressedBoundary_alternates I)

private theorem compressedReturnA_orbit {n : Nat} (I : Instance n)
    (x y : {x : Subtype (Boundary I) // I.ring x.val = Ring.A}) :
    (compressedReturnA I).SameCycle x y ↔ SameOrbit I.original x.val.val y.val.val := by
  exact (RingReturn.sameCycle_twoStep _ _ (compressedBoundary_alternates I) x y).trans
    ((RingReturn.sameCycle_compress _ _ x.val y.val).trans
      (sameOrbit_iff_sameCycle I.original x.val.val y.val.val).symm)

private abbrev LeftBoundary {n : Nat} (I : Instance n) :=
  {x : Subtype (Boundary I) // I.ring x.val = Ring.A}

private noncomputable def indexBoundaries {n : Nat} (I : Instance n) :
    Fin (boundaryPairs I) ≃ LeftBoundary I := by
  classical
  let sites := Finset.univ.filter fun x => Boundary I x ∧ I.ring x = Ring.A
  let pack : (↑sites : Type) ≃ LeftBoundary I :=
    { toFun := fun x =>
        ⟨⟨x.val, (Finset.mem_filter.mp x.property).2.1⟩, (Finset.mem_filter.mp x.property).2.2⟩
      invFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        x.val.property, x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card : Fintype.card (↑sites : Type) = boundaryPairs I := by
    rw [Fintype.card_coe, boundaryPairs, count_eq_card_filter]
  exact (Fintype.equivFinOfCardEq card).symm.trans pack

private noncomputable def indexedReturn {n : Nat} (I : Instance n) : Perm (boundaryPairs I) :=
  ofEquiv ((indexBoundaries I).symm.permCongr (compressedReturnA I))

private theorem indexedReturn_orbit {n : Nat} (I : Instance n)
    (x y : Station (boundaryPairs I)) :
    SameOrbit (indexedReturn I) x y ↔
      SameOrbit I.original (indexBoundaries I x).val.val (indexBoundaries I y).val.val := by
  refine (sameOrbit_iff_sameCycle (indexedReturn I) x y).trans ?_
  have congr := RingReturn.sameCycle_congr (indexBoundaries I).symm (compressedReturnA I)
    (indexBoundaries I x) (indexBoundaries I y)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at congr
  exact congr.trans (compressedReturnA_orbit I _ _)

private theorem indexedReturn_cycle_count {n : Nat} (I : Instance n) :
    count (CycleRep (indexedReturn I)) = mixedCount I := by
  classical
  let S := indexedReturn I
  let site (x : Station (boundaryPairs I)) := (indexBoundaries I x).val.val
  let orig := Finset.univ.filter fun x => CycleRep I.original x ∧ Mixed I x
  have siteMixed (x : Station (boundaryPairs I)) : Mixed I (site x) :=
    ⟨I.original.toFun (site x), ⟨1, rfl⟩, (indexBoundaries I x).val.property⟩
  have subset : (orbitReps S).card = orig.card := by
    apply Finset.card_bij (fun x _ => originalLabel I (site x))
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, representative_least I.original _,
        (mixed_invariant (representative_orbit I.original (site x))).mp (siteMixed x)⟩
    · intro x hx y hy eq
      exact cycleRep_unique (representative_least S ⟨x, hx⟩) (representative_least S ⟨y, hy⟩)
        ((indexedReturn_orbit I x y).mpr ((originalLabel_iff I _ _).mpr eq))
    · intro x hx
      obtain ⟨rep, hm⟩ := (Finset.mem_filter.mp hx).2
      -- A mixed orbit has an A-to-B outgoing slot.
      have cross (u v : Station n) (hu : SameOrbit I.original x u)
          (hv : SameOrbit I.original x v) (ru : I.ring u = Ring.A) (rv : I.ring v = Ring.B) :
          ∃ z, SameOrbit I.original x z ∧ Boundary I z ∧ I.ring z = Ring.A := by
        obtain ⟨z, hz, za, zb⟩ := orbit_transition I.original I.ring
          (sameOrbit_transitive I.original (sameOrbit_symmetric I.original hu) hv) ru rv
        exact ⟨z, sameOrbit_transitive I.original hu hz,
          fun h => Ring.noConfusion (za.symm.trans (h.trans zb)), za⟩
      have found : ∃ z, SameOrbit I.original x z ∧ Boundary I z ∧ I.ring z = Ring.A := by
        obtain ⟨u, hu, wrong⟩ := hm
        cases h₁ : I.ring x <;> cases h₂ : I.ring u
        · exact (wrong (h₁.trans h₂.symm)).elim
        · exact cross x u ⟨0, rfl⟩ hu h₁ h₂
        · exact cross u x hu ⟨0, rfl⟩ h₂ h₁
        · exact (wrong (h₁.trans h₂.symm)).elim
      obtain ⟨z, hz, zb, za⟩ := found
      let station := (indexBoundaries I).symm ⟨⟨z, zb⟩, za⟩
      have stationSite : site station = z := by simp [site, station]
      let y := representative S station
      have inOrbit : SameOrbit I.original (site station) (site y.val) :=
        (indexedReturn_orbit I station y.val).mp (representative_orbit S station)
      have path : SameOrbit I.original x (site y.val) :=
        sameOrbit_transitive I.original (stationSite.symm ▸ hz) inOrbit
      exact ⟨y.val, y.property, (cycleRep_unique rep (representative_least I.original _)
        (sameOrbit_transitive I.original path (representative_orbit I.original _))).symm⟩
  simpa only [S, card_orbitReps, orig, mixedCount, count_eq_card_filter] using subset

private theorem indexedReturn_sign {n : Nat} (I : Instance n) :
    Equiv.Perm.sign (toEquiv (indexedReturn I)) =
      (-1 : ℤˣ) ^ (boundaryPairs I - mixedCount I) := by
  rw [sign_cycleReps, indexedReturn_cycle_count]
  have h := mixed_count_le_boundaryPairs I
  have exponent : boundaryPairs I + mixedCount I =
      (boundaryPairs I - mixedCount I) + 2 * mixedCount I := by omega
  rw [exponent, pow_add, pow_mul]
  have square : (-1 : ℤˣ) ^ 2 = 1 := by decide
  simp [square]

private theorem corrected_return {n : Nat} (I : Instance n) (mixed : 0 < mixedCount I) :
    ∃ correction : Equiv.Perm (Station (boundaryPairs I)),
      Equiv.Perm.sign (toEquiv (indexedReturn I) * correction) = 1 ∧
      count (CycleRep (ofEquiv correction)) =
        boundaryPairs I - (boundaryPairs I - mixedCount I) % 2 := by
  classical
  let r := boundaryPairs I
  let t := mixedCount I
  have sig := indexedReturn_sign I
  have le := mixed_count_le_boundaryPairs I
  change t ≤ r at le
  change 0 < t at mixed
  by_cases even : (r - t) % 2 = 0
  · have even' : Even (r - t) := Nat.even_iff.mpr even
    refine ⟨1, by simp [sig, even'.neg_one_pow, r, t], ?_⟩
    let one := ofEquiv (1 : Equiv.Perm (Station r))
    have all : Finset.univ.filter (CycleRep one) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro y hy
      have orbit := (sameOrbit_iff_sameCycle one x y).mp hy
      change (1 : Equiv.Perm (Station r)).SameCycle x y at orbit
      rw [Equiv.Perm.sameCycle_one.mp orbit]
    change count (CycleRep one) = r - (r - t) % 2
    rw [count_eq_card_filter, all, Finset.card_fin, even, Nat.sub_zero]
  · have odd : (r - t) % 2 = 1 := by omega
    have rpos : 1 < r := by omega
    let a : Station r := ⟨0, by omega⟩
    let b : Station r := ⟨1, rpos⟩
    have different : a ≠ b := by
      intro h
      have impossible : (0 : Nat) = 1 := congrArg Fin.val h
      omega
    let correction := Equiv.swap a b
    have exponent : r - t = 2 * ((r - t) / 2) + 1 := by omega
    have negSign : Equiv.Perm.sign (toEquiv (indexedReturn I)) = -1 := by
      rw [sig]
      change (-1 : ℤˣ) ^ (r - t) = -1
      rw [exponent, pow_succ, pow_mul]
      have square : (-1 : ℤˣ) ^ 2 = 1 := by decide
      simp [square]
    refine ⟨correction, ?_, ?_⟩
    · rw [map_mul, negSign, Equiv.Perm.sign_swap different]
      decide
    · let p := ofEquiv correction
      change count (CycleRep p) = r - (r - t) % 2
      have support : correction.support.card = 2 := Equiv.Perm.card_support_swap different
      have typ : correction.cycleType.card = 1 :=
        Equiv.Perm.card_cycleType_eq_one.mpr (Equiv.Perm.isCycle_swap different)
      have card : r = correction.support.card + count (fun x => p.toFun x = x) := by
        have partition := partition_count (fun _ : Station r => True) (fun x => p.toFun x ≠ x)
        simp only [count_eq_card_filter, Finset.filter_true, Finset.card_fin, true_and, not_not] at partition
        rw [count_eq_card_filter]
        simpa [Equiv.Perm.support, p, ofEquiv] using partition
      rw [partition_count (CycleRep p) (fun x => p.toFun x ≠ x), card_nonfixed_reps]
      simp only [not_not, ← fixed_iff_cycleRep_and_fixed]
      change correction.cycleType.card + count (fun x => p.toFun x = x) = _
      omega

private theorem mixed_station_reaches_boundary {n : Nat} {I : Instance n} (middle : Perm n)
    (fixed : ∀ x, ¬ Boundary I x → middle.toFun x = I.original.toFun x)
    {x : Station n} (mixed : Mixed I x) :
    ∃ b, Boundary I b ∧ I.ring b = I.ring x ∧ SameOrbit middle x b := by
  classical
  obtain ⟨y, ⟨k, rfl⟩, different⟩ := mixed
  have walk (j : Nat) : (∃ b, Boundary I b ∧ I.ring b = I.ring x ∧ SameOrbit middle x b) ∨
      (stepPower middle.toFun j x = stepPower I.original.toFun j x ∧
        I.ring (stepPower I.original.toFun j x) = I.ring x) := by
    induction j with
    | zero => exact Or.inr ⟨rfl, rfl⟩
    | succ j ih =>
      rcases ih with done | ⟨endpoint, same⟩
      · exact Or.inl done
      · by_cases boundary : Boundary I (stepPower I.original.toFun j x)
        · exact Or.inl ⟨_, boundary, same, j, endpoint⟩
        · exact Or.inr ⟨by
            change middle.toFun (stepPower middle.toFun j x) =
              I.original.toFun (stepPower I.original.toFun j x)
            rw [endpoint, fixed _ boundary],
            (not_not.mp boundary).symm.trans same⟩
  rcases walk k with done | ⟨_, same⟩
  · exact done
  · exact (different same.symm).elim

private noncomputable def boundaryCoordinates {n : Nat} (I : Instance n) :
    (Station (boundaryPairs I) ⊕ Station (boundaryPairs I)) ≃ Subtype (Boundary I) :=
  (Equiv.sumCongr (indexBoundaries I) (indexBoundaries I)).trans
    (RingReturn.twoSides (compressedBoundaries I) (fun x => I.ring x.val = Ring.A)
      (compressedBoundary_alternates I))

private theorem boundaryCoordinates_left {n : Nat} (I : Instance n)
    (x : Station (boundaryPairs I)) :
    I.ring (boundaryCoordinates I (.inl x)).val = Ring.A := (indexBoundaries I x).property

private theorem boundaryCoordinates_right {n : Nat} (I : Instance n)
    (x : Station (boundaryPairs I)) :
    I.ring (boundaryCoordinates I (.inr x)).val = Ring.B := by
  change I.ring (compressedBoundaries I (indexBoundaries I x).val).val = Ring.B
  have no := mt (compressedBoundary_alternates I (indexBoundaries I x).val).mp
    (Classical.not_not.mpr (indexBoundaries I x).property)
  cases h : I.ring (compressedBoundaries I (indexBoundaries I x).val).val
  · exact (no h).elim
  · rfl

private theorem original_in_boundaryCoordinates {n : Nat} (I : Instance n) :
    (boundaryCoordinates I).permCongr (RingReturn.cross 1 (toEquiv (indexedReturn I))) =
      compressedBoundaries I := by
  let e := Equiv.sumCongr (indexBoundaries I) (indexBoundaries I)
  let q := RingReturn.twoSides (compressedBoundaries I) (fun x => I.ring x.val = Ring.A)
    (compressedBoundary_alternates I)
  have transport : e.permCongr (RingReturn.cross 1 (toEquiv (indexedReturn I))) =
      RingReturn.cross 1 (compressedReturnA I) := by
    apply Equiv.ext
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    cases w with
    | inl x => rfl
    | inr x =>
      change Sum.inl (indexBoundaries I (toEquiv (indexedReturn I) x)) =
        Sum.inl (compressedReturnA I (indexBoundaries I x))
      simp [indexedReturn, ofEquiv, toEquiv]
  change (e.trans q).permCongr _ = _
  rw [show (e.trans q).permCongr (RingReturn.cross 1 (toEquiv (indexedReturn I))) =
      q.permCongr (e.permCongr (RingReturn.cross 1 (toEquiv (indexedReturn I)))) from rfl,
    transport]
  exact RingReturn.alternating_in_twoSides _ _ _

private noncomputable def boundaryRewire {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) : Equiv.Perm (Subtype (Boundary I)) :=
  (boundaryCoordinates I).permCongr (RingReturn.cross ((toEquiv (indexedReturn I))⁻¹ * x) y)

open Classical in
private noncomputable def rewiredMiddle {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) : Perm n :=
  ofEquiv (toEquiv I.original * Equiv.Perm.ofSubtype (boundaryRewire I x y))

private theorem rewiredMiddle_fixed {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) (z : Station n) (hz : ¬ Boundary I z) :
    (rewiredMiddle I x y).toFun z = I.original.toFun z := by
  classical
  change I.original.toFun (Equiv.Perm.ofSubtype (boundaryRewire I x y) z) = I.original.toFun z
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hz]

private theorem rewiredMiddle_preserves_ring {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) (z : Station n) :
    I.ring ((rewiredMiddle I x y).toFun z) = I.ring z := by
  classical
  by_cases active : Boundary I z
  · change I.ring (I.original.toFun (Equiv.Perm.ofSubtype (boundaryRewire I x y) z)) = I.ring z
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ active]
    obtain ⟨w, hw⟩ := (boundaryCoordinates I).surjective ⟨z, active⟩
    have source : z = (boundaryCoordinates I w).val := (congrArg Subtype.val hw).symm
    have rewired : (boundaryRewire I x y ⟨z, active⟩).val =
        (boundaryCoordinates I (RingReturn.cross ((toEquiv (indexedReturn I))⁻¹ * x) y w)).val := by
      rw [← hw]
      simp [boundaryRewire]
    rw [rewired, source]
    cases w with
    | inl a =>
      simp only [RingReturn.cross_left, boundaryCoordinates_left]
      generalize hD : boundaryCoordinates I (.inr (((toEquiv (indexedReturn I))⁻¹ * x) a)) = d
      have different := d.property
      have right : I.ring d.val = Ring.B := by
        subst d
        exact boundaryCoordinates_right I _
      unfold Boundary at different
      rw [right] at different
      cases h : I.ring (I.original.toFun d.val) <;> simp_all
    | inr a =>
      simp only [RingReturn.cross_right, boundaryCoordinates_right]
      generalize hD : boundaryCoordinates I (.inl (y a)) = d
      have different := d.property
      have left : I.ring d.val = Ring.A := by
        subst d
        exact boundaryCoordinates_left I _
      unfold Boundary at different
      rw [left] at different
      cases h : I.ring (I.original.toFun d.val) <;> simp_all
  · rw [rewiredMiddle_fixed I x y z active]
    exact (Classical.not_not.mp active).symm

private theorem rewiredMiddle_compression {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) :
    RingReturn.compress (toEquiv (rewiredMiddle I x y)) (Boundary I) =
      (boundaryCoordinates I).permCongr (Equiv.sumCongr x y) := by
  classical
  let lifted := Equiv.Perm.ofSubtype (boundaryRewire I x y)
  have inactive (z : Station n) (hz : ¬ Boundary I z) : lifted z = z :=
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hz
  have closed (z : Station n) : Boundary I (lifted z) ↔ Boundary I z := by
    by_cases hz : Boundary I z
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (boundaryRewire I x y) hz]
      exact iff_of_true (boundaryRewire I x y ⟨z, hz⟩).property hz
    · rw [inactive z hz]
  have restricted : lifted.subtypePerm closed = boundaryRewire I x y := by
    apply Equiv.ext
    intro z
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_apply_of_mem (boundaryRewire I x y) z.property
  change RingReturn.compress (toEquiv I.original * lifted) (Boundary I) = _
  rw [RingReturn.compress_mul_supported _ _ _ inactive closed, restricted]
  change compressedBoundaries I * boundaryRewire I x y = _
  rw [← original_in_boundaryCoordinates I, boundaryRewire, ← Equiv.permCongr_mul,
    RingReturn.rewire_cross]

private theorem rewiredMiddle_joined {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I)))
    (fullX : ∀ a b, x.SameCycle a b) (fullY : ∀ a b, y.SameCycle a b)
    (a b : Station n) (ha : Mixed I a) (hb : Mixed I b) (same : I.ring a = I.ring b) :
    SameOrbit (rewiredMiddle I x y) a b := by
  let middle := rewiredMiddle I x y
  obtain ⟨c, hc, rc, reachC⟩ := mixed_station_reaches_boundary middle (rewiredMiddle_fixed I x y) ha
  obtain ⟨d, hd, rd, reachD⟩ := mixed_station_reaches_boundary middle (rewiredMiddle_fixed I x y) hb
  suffices across : SameOrbit middle c d from
    sameOrbit_transitive middle (sameOrbit_transitive middle reachC across)
      (sameOrbit_symmetric middle reachD)
  apply (sameOrbit_iff_sameCycle middle c d).mpr
  apply (RingReturn.sameCycle_compress (toEquiv middle) (Boundary I) ⟨c, hc⟩ ⟨d, hd⟩).mp
  change (RingReturn.compress (toEquiv (rewiredMiddle I x y)) (Boundary I)).SameCycle _ _
  rw [rewiredMiddle_compression]
  obtain ⟨u, hu⟩ := (boundaryCoordinates I).surjective ⟨c, hc⟩
  obtain ⟨v, hv⟩ := (boundaryCoordinates I).surjective ⟨d, hd⟩
  rw [← hu, ← hv]
  apply (RingReturn.sameCycle_congr (boundaryCoordinates I) _ _ _).mpr
  have equal : I.ring (boundaryCoordinates I u).val = I.ring (boundaryCoordinates I v).val := by
    rw [hu, hv]
    exact rc.trans (same.trans rd.symm)
  cases u <;> cases v
  · exact RingReturn.sum_left_orbit x y (fullX _ _)
  · have impossible : Ring.A = Ring.B := (boundaryCoordinates_left I _).symm.trans
      (equal.trans (boundaryCoordinates_right I _))
    cases impossible
  · have impossible : Ring.B = Ring.A := (boundaryCoordinates_right I _).symm.trans
      (equal.trans (boundaryCoordinates_left I _))
    cases impossible
  · exact RingReturn.sum_right_orbit x y (fullY _ _)

open Classical in
private noncomputable def liftedRewire {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) : Perm n :=
  ofEquiv (Equiv.Perm.ofSubtype (boundaryRewire I x y))

private theorem liftedRewire_orbit {n : Nat} (I : Instance n)
    (x y d : Equiv.Perm (Station (boundaryPairs I)))
    (h : x * d⁻¹ * y = toEquiv (indexedReturn I))
    (a b : Station (boundaryPairs I)) :
    SameOrbit (liftedRewire I x y) (boundaryCoordinates I (.inl a)).val
        (boundaryCoordinates I (.inl b)).val ↔
      SameOrbit (ofEquiv d) a b := by
  classical
  let s := toEquiv (indexedReturn I)
  let e := boundaryCoordinates I
  have product : y * (s⁻¹ * x) = d := by
    rw [show s = x * d⁻¹ * y from h.symm]
    group
  refine (sameOrbit_iff_sameCycle _ _ _).trans ?_
  change (Equiv.Perm.ofSubtype (boundaryRewire I x y)).SameCycle (e (.inl a)).val (e (.inl b)).val ↔ _
  rw [RingReturn.ofSubtype_sameCycle]
  change (e.permCongr (RingReturn.cross (s⁻¹ * x) y)).SameCycle _ _ ↔ _
  rw [RingReturn.sameCycle_congr, RingReturn.cross_left_sameCycle, product]
  exact (sameOrbit_iff_sameCycle (ofEquiv d) a b).symm

private theorem liftedRewire_on_boundary {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I)))
    (z : Station n) (hz : Boundary I z) :
    (liftedRewire I x y).toFun z = (boundaryRewire I x y ⟨z, hz⟩).val := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_mem (boundaryRewire I x y) hz

private theorem liftedRewire_moves_iff {n : Nat} (I : Instance n)
    (x y : Equiv.Perm (Station (boundaryPairs I))) (z : Station n) :
    (liftedRewire I x y).toFun z ≠ z ↔ Boundary I z := by
  classical
  by_cases active : Boundary I z
  · have different : I.ring ((liftedRewire I x y).toFun z) ≠ I.ring z := by
      rw [liftedRewire_on_boundary I x y z active]
      obtain ⟨w, hw⟩ := (boundaryCoordinates I).surjective ⟨z, active⟩
      have equality : z = (boundaryCoordinates I w).val := (congrArg Subtype.val hw).symm
      rw [← hw, boundaryRewire, Equiv.permCongr_apply, Equiv.symm_apply_apply, equality]
      cases w
      · rw [RingReturn.cross_left, boundaryCoordinates_left, boundaryCoordinates_right]
        decide
      · rw [RingReturn.cross_right, boundaryCoordinates_right, boundaryCoordinates_left]
        decide
    exact iff_of_true (fun h => different (congrArg I.ring h)) active
  · have eq : (liftedRewire I x y).toFun z = z :=
      Equiv.Perm.ofSubtype_apply_of_not_mem (boundaryRewire I x y) active
    simp [eq, active]

private theorem relativeRewire_cycle_count {n : Nat} (I : Instance n)
    (x y d : Equiv.Perm (Station (boundaryPairs I))) (h : x * d⁻¹ * y = toEquiv (indexedReturn I)) :
    count (fun z => CycleRep (liftedRewire I x y) z ∧ Boundary I z) =
      count (CycleRep (ofEquiv d)) := by
  classical
  let delta := liftedRewire I x y
  let fromLeft (a : Station (boundaryPairs I)) := (boundaryCoordinates I (.inl a)).val
  let leftReps := orbitReps (ofEquiv d)
  let movedReps := Finset.univ.filter fun z => CycleRep delta z ∧ Boundary I z
  have deltaOrbit (a b : Station (boundaryPairs I)) :
      SameOrbit delta (fromLeft a) (fromLeft b) ↔ SameOrbit (ofEquiv d) a b :=
    liftedRewire_orbit I x y d h a b
  have cycleInBoundary {a b : Station n} (path : SameOrbit delta a b)
      (bound : Boundary I a) : Boundary I b := by
    have moved : a ∈ (toEquiv delta).support :=
      Equiv.Perm.mem_support.mpr ((liftedRewire_moves_iff I x y a).mpr bound)
    exact (liftedRewire_moves_iff I x y b).mp (Equiv.Perm.mem_support.mp
      (((sameOrbit_iff_sameCycle delta a b).mp path).mem_support_iff.mp moved))
  have card : leftReps.card = movedReps.card := by
    apply Finset.card_bij (fun a _ => (representative delta (fromLeft a)).val)
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, representative_least delta _,
        cycleInBoundary (representative_orbit delta (fromLeft a))
          (boundaryCoordinates I (.inl a)).property⟩
    · intro a ha b hb eq
      have path := representative_orbit delta (fromLeft b)
      rw [← eq] at path
      apply cycleRep_unique (representative_least (ofEquiv d) ⟨a, ha⟩)
        (representative_least (ofEquiv d) ⟨b, hb⟩)
      exact (deltaOrbit a b).mp (sameOrbit_transitive delta
        (representative_orbit delta (fromLeft a)) (sameOrbit_symmetric delta path))
    · intro z hz
      obtain ⟨least, active⟩ := (Finset.mem_filter.mp hz).2
      have meets : ∃ a, SameOrbit delta (fromLeft a) z := by
        obtain ⟨w, hw⟩ := (boundaryCoordinates I).surjective ⟨z, active⟩
        have original : (boundaryCoordinates I w).val = z := congrArg Subtype.val hw
        cases w with
        | inl a => exact ⟨a, 0, original⟩
        | inr b =>
          have step : delta.toFun z = fromLeft (y b) := by
            rw [liftedRewire_on_boundary I x y z active, ← hw, boundaryRewire,
              Equiv.permCongr_apply, Equiv.symm_apply_apply, RingReturn.cross_right]
          exact ⟨y b, sameOrbit_symmetric delta ⟨1, step⟩⟩
      obtain ⟨a, ha⟩ := meets
      let b := representative (ofEquiv d) a
      have leftStep := (deltaOrbit a b.val).mpr (representative_orbit (ofEquiv d) a)
      have path := sameOrbit_transitive delta
        (sameOrbit_transitive delta (sameOrbit_symmetric delta leftStep) ha)
        (show SameOrbit delta z z from ⟨0, rfl⟩)
      exact ⟨b.val, b.property, (cycleRep_unique least
        (representative_least delta _) (sameOrbit_transitive delta
          (sameOrbit_symmetric delta path) (representative_orbit delta _))).symm⟩
  rw [count_eq_card_filter, ← card_orbitReps]
  exact card.symm

private theorem mixed_optimal_of_corrected_factors {n : Nat} {I : Instance n}
    (mixed : 0 < mixedCount I) (pins : MixedPins I)
    (d u v : Equiv.Perm (Station (boundaryPairs I)))
    (factorization : toEquiv (indexedReturn I) * d = u * v)
    (fullU : ∀ a b, u.SameCycle a b) (fullV : ∀ a b, v.SameCycle a b)
    (defect : count (CycleRep (ofEquiv d)) =
      boundaryPairs I - (boundaryPairs I - mixedCount I) % 2) :
    Optimal I (monoCount I + boundaryPairs I + (boundaryPairs I - mixedCount I) % 2)
      (2 * boundaryPairs I + monoCount I) := by
  classical
  obtain ⟨x, y, h, fullX, fullY⟩ := RingReturn.conjugated_factors _ _ _ _ factorization fullU fullV
  let delta := liftedRewire I x y
  let middle := rewiredMiddle I x y
  obtain ⟨moves, product, len, used⟩ := exact_factor_on_support delta
  have legal : Legal I moves := by
    intro s hs
    obtain ⟨distinct, h₁, h₂⟩ := used s hs
    exact ⟨distinct, pins.1 _ ((liftedRewire_moves_iff I x y _).mp h₁),
      pins.1 _ ((liftedRewire_moves_iff I x y _).mp h₂)⟩
  have endpoint (z : Station n) : middle.toFun z = replay I moves z := by
    rw [replay_product, product, Equiv.Perm.mul_apply]
    rfl
  have partition : count (Boundary I) + count (fun z => ¬ Boundary I z) = n := by
    have eq := partition_count (fun _ : Station n => True) (Boundary I)
    simp only [count_eq_card_filter, true_and, Finset.filter_true, Finset.card_fin] at eq ⊢
    exact eq.symm
  have reps : (orbitReps delta).card =
      (boundaryPairs I - (boundaryPairs I - mixedCount I) % 2) + count (fun z => ¬ Boundary I z) := by
    rw [card_orbitReps, partition_count (CycleRep delta) (Boundary I),
      relativeRewire_cycle_count I x y d h, defect]
    congr 1
    apply congrArg count
    funext z
    apply propext
    have fixed : ¬ Boundary I z ↔ delta.toFun z = z :=
      not_congr (liftedRewire_moves_iff I x y z) |>.symm.trans not_not
    exact ⟨fun h => h.2, fun hz => ⟨((fixed_iff_cycleRep_and_fixed delta z).mp (fixed.mp hz)).1, hz⟩⟩
  have short : moves.length = boundaryPairs I + (boundaryPairs I - mixedCount I) % 2 := by
    rw [boundary_count] at partition
    have tLe := mixed_count_le_boundaryPairs I
    have positive : 0 < boundaryPairs I := mixed.trans_le tLe
    rw [reps] at len
    omega
  exact mixed_optimal_of_boundary_repair mixed pins middle moves legal endpoint
    (rewiredMiddle_preserves_ring I x y) (rewiredMiddle_fixed I x y)
    (rewiredMiddle_joined I x y fullX fullY) short

/-- It remains to prove the classical full-cycle factorization of an even
permutation. This reduction consumes that mathematical result only. -/
theorem statement_of_even_full_cycle_factorization
    (factor : ∀ (k : Nat) (p : Equiv.Perm (Fin k)), Equiv.Perm.sign p = 1 →
      ∃ u v : Equiv.Perm (Fin k), p = u * v ∧
        (∀ a b, u.SameCycle a b) ∧ (∀ a b, v.SameCycle a b)) :
    RingSpec.statement := by
  intro n I
  dsimp only
  refine ⟨fun mixed => ⟨mixed_feasible_iff mixed, ?_⟩,
    fun unmixed => ⟨unmixed_feasible_iff unmixed, unmixed_optimal_of_pins unmixed⟩⟩
  intro pins
  obtain ⟨d, sign, count⟩ := corrected_return I mixed
  obtain ⟨u, v, product, fullU, fullV⟩ := factor _ _ sign
  exact mixed_optimal_of_corrected_factors mixed pins d u v product fullU fullV count

private def BlockCycle {n : Nat} (p : Perm n) (s : Finset (Station n)) : Prop :=
  (∀ x ∉ s, p.toFun x = x) ∧ (∀ x ∈ s, ∀ y ∈ s, SameOrbit p x y)

private theorem BlockCycle.closed {n : Nat} {p : Perm n} {s : Finset (Station n)}
    (block : BlockCycle p s) {x : Station n} (hx : x ∈ s) : p.toFun x ∈ s := by
  by_contra h
  have eq := block.1 (p.toFun x) h
  have original : p.toFun x = x := (toEquiv p).injective eq
  exact h (original.symm ▸ hx)

private theorem BlockCycle.inv {n : Nat} {p : Perm n} {s : Finset (Station n)}
    (block : BlockCycle p s) : BlockCycle (ofEquiv (toEquiv p)⁻¹) s := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ((toEquiv p).symm_apply_eq).mpr (block.1 x hx).symm
  · intro x hx y hy
    apply (sameOrbit_iff_sameCycle _ x y).mpr
    exact Equiv.Perm.SameCycle.inv ((sameOrbit_iff_sameCycle p x y).mp (block.2 x hx y hy))

private theorem block_join {n : Nat} {p q : Perm n} {s t : Finset (Station n)}
    (sp : BlockCycle p s) (tq : BlockCycle q t) (disjoint : Disjoint s t)
    {a b : Station n} (ha : a ∈ s) (hb : b ∈ t) :
    BlockCycle (ofEquiv (toEquiv p * toEquiv q * Equiv.swap a b)) (s ∪ t) := by
  classical
  let r := ofEquiv (toEquiv p * toEquiv q)
  let result := swapSuccessors r (a, b)
  have first (x : Station n) (hx : x ∈ s) : r.toFun x = p.toFun x := by
    change p.toFun (q.toFun x) = _
    rw [tq.1 x (Finset.disjoint_left.mp disjoint hx)]
  have second (x : Station n) (hx : x ∈ t) : r.toFun x = q.toFun x := by
    change p.toFun (q.toFun x) = _
    exact sp.1 _ (Finset.disjoint_left.mp disjoint.symm (tq.closed hx))
  have pathS (x y : Station n) (hx : x ∈ s) (hy : y ∈ s) : SameOrbit r x y := by
    refine (orbit_of_step_closed p (P := fun z => z ∈ s ∧ SameOrbit r x z)
      ?_ ⟨hx, 0, rfl⟩ (sp.2 x hx y hy)).2
    intro z hz
    exact ⟨sp.closed hz.1, sameOrbit_transitive r hz.2 ⟨1, first z hz.1⟩⟩
  have pathT (x y : Station n) (hx : x ∈ t) (hy : y ∈ t) : SameOrbit r x y := by
    refine (orbit_of_step_closed q (P := fun z => z ∈ t ∧ SameOrbit r x z)
      ?_ ⟨hx, 0, rfl⟩ (tq.2 x hx y hy)).2
    intro z hz
    exact ⟨tq.closed hz.1, sameOrbit_transitive r hz.2 ⟨1, second z hz.1⟩⟩
  have separate : ¬ SameOrbit r a b := by
    intro h
    exact Finset.disjoint_left.mp disjoint
      (orbit_of_step_closed r (P := fun z => z ∈ s)
        (fun z hz => (first z hz).symm ▸ sp.closed hz) ha h) hb
  have link := swapped_slots_join r a b separate
  have still {x y : Station n} (h : SameOrbit r x y) : SameOrbit result x y := by
    exact (join_orbits r a b (fun z => (representative r z).val)
      (fun x y => (sameOrbit_iff_sameCycle r x y).trans ⟨
        fun h => congrArg Subtype.val
          (representative_eq_of_orbit r ((sameOrbit_iff_sameCycle r x y).mpr h)),
        fun eq => (sameOrbit_iff_sameCycle r x y).mp (by
          have hy := representative_orbit r y
          rw [← eq] at hy
          exact sameOrbit_transitive r (representative_orbit r x) (sameOrbit_symmetric r hy))⟩)
      (fun eq => separate (by
        have hb' := representative_orbit r b
        rw [← eq] at hb'
        exact sameOrbit_transitive r (representative_orbit r a) (sameOrbit_symmetric r hb')))
      x y).mpr (congrArg (joinLabel _ _) (congrArg Subtype.val (representative_eq_of_orbit r h)))
  change BlockCycle result (s ∪ t)
  refine ⟨?_, ?_⟩
  · intro z hz
    have hs : z ∉ s := fun h => hz (Finset.mem_union_left _ h)
    have ht : z ∉ t := fun h => hz (Finset.mem_union_right _ h)
    have na : z ≠ a := fun h => hs (h.symm ▸ ha)
    have nb : z ≠ b := fun h => ht (h.symm ▸ hb)
    rw [swapSuccessors_apply]
    simp [exchange, na, nb, r, ofEquiv, toEquiv, sp.1 z hs, tq.1 z ht]
  · intro x hx y hy
    have all (z : Station n) (hz : z ∈ s ∪ t) : SameOrbit result a z := by
      rcases Finset.mem_union.mp hz with h | h
      · exact still (pathS a z ha h)
      · exact sameOrbit_transitive result link (still (pathT b z hb h))
    exact sameOrbit_transitive result (sameOrbit_symmetric result (all x hx)) (all y hy)

private def DoubleBlock {n : Nat} (p : Equiv.Perm (Station n)) (s : Finset (Station n)) : Prop :=
  ∃ u v : Equiv.Perm (Station n), p = u * v ∧
    BlockCycle (ofEquiv u) s ∧ BlockCycle (ofEquiv v) s

private theorem blocks_commute {n : Nat} {s t : Finset (Station n)}
    {p q : Equiv.Perm (Station n)} (hp : BlockCycle (ofEquiv p) s) (hq : BlockCycle (ofEquiv q) t)
    (disjoint : Disjoint s t) : Commute p q := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases h : x ∈ s
  · exact Or.inr (hq.1 x (Finset.disjoint_left.mp disjoint h))
  · exact Or.inl (hp.1 x h)

private theorem doubleBlock_join {n : Nat} {p q : Equiv.Perm (Station n)} {s t : Finset (Station n)}
    (first : DoubleBlock p s) (second : DoubleBlock q t) (disjoint : Disjoint s t)
    {a b : Station n} (ha : a ∈ s) (hb : b ∈ t) : DoubleBlock (p * q) (s ∪ t) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := first
  obtain ⟨w, z, rfl, hw, hz⟩ := second
  let k := Equiv.swap a b
  have swapSq : k * k = 1 := Equiv.swap_mul_self a b
  have cross := blocks_commute hv hw disjoint
  have left : BlockCycle (ofEquiv (u * w * k)) (s ∪ t) := block_join hu hw disjoint ha hb
  have right : BlockCycle (ofEquiv (k * (v * z))) (s ∪ t) := by
    have turned := (block_join hv.inv hz.inv disjoint ha hb).inv
    have commute := blocks_commute hv hz disjoint
    have eq : (v⁻¹ * z⁻¹ * k)⁻¹ = k * (v * z) := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, commute.eq]
      simp [k]
    exact eq ▸ turned
  refine ⟨u * w * k, k * (v * z), ?_, left, right⟩
  calc
    u * v * (w * z) = u * (v * w) * z := by simp [mul_assoc]
    _ = u * (w * v) * z := by rw [cross.eq]
    _ = (u * w * k) * (k * (v * z)) := by
      simp only [mul_assoc]
      rw [← mul_assoc k, swapSq, one_mul]

private theorem odd_doubleBlock {n : Nat} {p : Equiv.Perm (Station n)} {s : Finset (Station n)}
    (block : p.IsCycleOn s) (fixed : ∀ x ∉ s, p x = x) (odd : Odd s.card) :
    DoubleBlock p s := by
  obtain ⟨k, hk⟩ := odd
  let half := p ^ (k + 1)
  have fixedHalf (x : Station n) (hx : x ∉ s) : half x = x := by
    change (p ^ (k + 1)) x = x
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (fixed x hx) _
  have square : half ^ 2 = p := by
    rw [show half ^ 2 = p ^ (s.card + 1) by
      dsimp [half]
      rw [← pow_mul]
      congr 1
      omega]
    apply Equiv.ext
    intro x
    by_cases inside : x ∈ s
    · rw [pow_succ', Equiv.Perm.mul_apply, block.pow_card_apply inside]
    · rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (fixed x inside), fixed x inside]
  refine ⟨half, half, (pow_two half).symm ▸ square.symm, ?_⟩
  have blockHalf : BlockCycle (ofEquiv half) s := by
    refine ⟨fixedHalf, ?_⟩
    intro a ha b hb
    obtain ⟨j, hj⟩ := (block.2 ha hb).exists_nat_pow_eq
    apply (sameOrbit_iff_sameCycle _ a b).mpr
    refine ⟨Int.ofNat (2 * j), ?_⟩
    change (half ^ ((2 * j : Nat) : Int)) a = b
    rw [zpow_natCast, pow_mul, square, hj]
  exact ⟨blockHalf, blockHalf⟩

private theorem block_append_one {n : Nat} {p : Equiv.Perm (Station n)}
    {s : Finset (Station n)} (hp : BlockCycle (ofEquiv p) s)
    {a x : Station n} (ha : a ∈ s) (fresh : x ∉ s) :
    BlockCycle (ofEquiv (p * Equiv.swap a x)) (insert x s) := by
  have one : BlockCycle (ofEquiv (1 : Equiv.Perm (Station n))) ({x} : Finset (Station n)) := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro y hy z hz
    rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz]
    exact ⟨0, rfl⟩
  have disjoint : Disjoint s ({x} : Finset (Station n)) := by simp [fresh]
  have joined := block_join hp one disjoint ha (Finset.mem_singleton.mpr rfl)
  simpa [Finset.union_comm] using joined

private theorem anchor_swap_square {n : Nat} (a u v : Station n)
    (au : a ≠ u) (av : a ≠ v) (uv : u ≠ v) :
    (Equiv.swap a u * Equiv.swap a v) * (Equiv.swap a u * Equiv.swap a v) =
      Equiv.swap a v * Equiv.swap a u := by
  apply Equiv.ext
  intro x
  by_cases ha : x = a
  · simp [ha, Equiv.Perm.mul_apply, Equiv.swap_apply_def, uv, Ne.symm au,
      Ne.symm av, Ne.symm uv]
  · by_cases hu : x = u
    · simp [hu, Equiv.Perm.mul_apply, Equiv.swap_apply_def, uv, Ne.symm au,
        Ne.symm av, Ne.symm uv]
    · by_cases hv : x = v
      · simp [hv, Equiv.Perm.mul_apply, Equiv.swap_apply_def, uv, Ne.symm au,
          Ne.symm av, Ne.symm uv]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, ha, hu, hv]

private theorem doubleBlock_insert_two {n : Nat} {p : Equiv.Perm (Station n)}
    {s : Finset (Station n)} (hp : DoubleBlock p s)
    {a u v : Station n} (ha : a ∈ s) (hu : u ∉ s) (hv : v ∉ s) (uv : u ≠ v) :
    DoubleBlock (p * (Equiv.swap a v * Equiv.swap a u)) (insert u (insert v s)) := by
  obtain ⟨l, r, rfl, hl, hr⟩ := hp
  let b := r a
  let tri := Equiv.swap b u * Equiv.swap b v
  have hb : b ∈ s := hr.closed ha
  have bu : b ≠ u := fun h => hu (h ▸ hb)
  have bv : b ≠ v := fun h => hv (h ▸ hb)
  have valid (q : Equiv.Perm (Station n)) (hq : BlockCycle (ofEquiv q) s) :
      BlockCycle (ofEquiv (q * tri)) (insert u (insert v s)) := by
    have first := block_append_one hq hb hu
    have second := block_append_one first (Finset.mem_insert_of_mem hb)
      (show v ∉ insert u s from by simp [hv, Ne.symm uv])
    convert second using 1
    · simp [tri, mul_assoc]
    · ext z
      simp only [Finset.mem_insert]
      tauto
  have invValid : BlockCycle (ofEquiv (tri * r)) (insert u (insert v s)) := by
    have first := block_append_one hr.inv hb hv
    have second := block_append_one first (Finset.mem_insert_of_mem hb)
      (show u ∉ insert v s from by simp [hu, uv])
    have inverted := second.inv
    have eq : (r⁻¹ * Equiv.swap b v * Equiv.swap b u)⁻¹ = tri * r := by
      simp [tri, mul_inv_rev, mul_assoc]
    exact eq ▸ inverted
  have conj : (Equiv.swap b v * Equiv.swap b u) * r =
      r * (Equiv.swap a v * Equiv.swap a u) := by
    have rU : r u = u := hr.1 u hu
    have rV : r v = v := hr.1 v hv
    symm
    rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul r, rV, mul_assoc,
      Equiv.mul_swap_eq_swap_mul r, rU, ← mul_assoc]
  refine ⟨l * tri, tri * r, ?_, valid l hl, invValid⟩
  calc
    l * r * (Equiv.swap a v * Equiv.swap a u) = l * ((Equiv.swap b v * Equiv.swap b u) * r) := by
      rw [mul_assoc, conj]
    _ = (l * tri) * (tri * r) := by
      rw [← anchor_swap_square b u v bu bv uv]
      simp [tri, mul_assoc]

private theorem list_block {n : Nat} (l : List (Station n)) (nodup : l.Nodup) :
    BlockCycle (ofEquiv l.formPerm) l.toFinset := by
  refine ⟨fun x h => List.formPerm_apply_of_notMem (by simpa using h), ?_⟩
  intro x hx y hy
  exact (sameOrbit_iff_sameCycle (ofEquiv l.formPerm) x y).mpr
    (nodup.isCycleOn_formPerm.2 (by simpa using hx) (by simpa using hy))

private theorem list_insert_two {n : Nat} (a u v : Station n) (tail : List (Station n))
    (nodup : (a :: u :: v :: tail).Nodup) :
    (a :: u :: v :: tail).formPerm =
      (a :: tail).formPerm * (Equiv.swap a v * Equiv.swap a u) := by
  have notA := (List.nodup_cons.mp nodup).1
  have notU := (List.nodup_cons.mp nodup.of_cons).1
  have notV := (List.nodup_cons.mp nodup.of_cons.of_cons).1
  have au : a ≠ u := fun h => notA (by simp [h])
  have av : a ≠ v := fun h => notA (by simp [h])
  have uv : u ≠ v := fun h => notU (by simp [h])
  have swapEq : Equiv.swap a u * Equiv.swap u v = Equiv.swap a v * Equiv.swap a u := by
    rw [Equiv.mul_swap_eq_swap_mul]
    simp [Equiv.swap_apply_def, Ne.symm av, Ne.symm uv]
  cases tail with
  | nil => simpa using swapEq
  | cons b tail =>
    let rest := (b :: tail).formPerm
    let tri := Equiv.swap a u * Equiv.swap u v
    have ab : a ≠ b := fun h => notA (by simp [h])
    have ub : u ≠ b := fun h => notU (by simp [h])
    have vb : v ≠ b := fun h => notV (by simp [h])
    have endA : tri v = a := by
      simp [tri, Equiv.Perm.mul_apply]
    have fixedB : tri b = b := by
      simp [tri, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Ne.symm ab, Ne.symm ub, Ne.symm vb]
    have through : tri * Equiv.swap v b = Equiv.swap a b * tri := by
      rw [Equiv.mul_swap_eq_swap_mul, endA, fixedB]
    have fixedA : rest a = a := List.formPerm_apply_of_notMem
      (fun h => notA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    have fixedU : rest u = u := List.formPerm_apply_of_notMem
      (fun h => notU (List.mem_cons_of_mem _ h))
    have fixedV : rest v = v := List.formPerm_apply_of_notMem notV
    have reordered : rest * tri = tri * rest := by
      unfold tri
      rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul rest, fixedA, fixedU, mul_assoc,
        Equiv.mul_swap_eq_swap_mul rest, fixedU, fixedV, ← mul_assoc]
    simp only [List.formPerm_cons_cons]
    change Equiv.swap a u * (Equiv.swap u v * (Equiv.swap v b * rest)) =
      Equiv.swap a b * rest * (Equiv.swap a v * Equiv.swap a u)
    rw [← swapEq]
    change Equiv.swap a u * (Equiv.swap u v * (Equiv.swap v b * rest)) =
      Equiv.swap a b * rest * tri
    calc
      _ = (tri * Equiv.swap v b) * rest := by simp [tri, mul_assoc]
      _ = Equiv.swap a b * (tri * rest) := by rw [through, mul_assoc]
      _ = _ := by rw [← reordered, ← mul_assoc]

set_option linter.unusedSimpArgs false in
private theorem even_pair_base {n : Nat} (a b c d : Station n) (all : [a, b, c, d].Nodup) :
    DoubleBlock ([a, b].formPerm * [c, d].formPerm) ([a, b, c, d].toFinset) := by
  let l := [a, c, b, d]
  have swap : l.Perm [a, b, c, d] := (List.Perm.swap b c [d]).cons a
  have nodup := swap.nodup_iff.mpr all
  have same := List.toFinset_eq_of_perm _ _ swap
  refine ⟨l.formPerm, l.formPerm, ?_, same ▸ list_block l nodup, same ▸ list_block l nodup⟩
  have ab : a ≠ b := fun h => (List.nodup_cons.mp all).1 (by simp [h])
  have ac : a ≠ c := fun h => (List.nodup_cons.mp all).1 (by simp [h])
  have ad : a ≠ d := fun h => (List.nodup_cons.mp all).1 (by simp [h])
  have bc : b ≠ c := fun h => (List.nodup_cons.mp all.of_cons).1 (by simp [h])
  have bd : b ≠ d := fun h => (List.nodup_cons.mp all.of_cons).1 (by simp [h])
  have cd : c ≠ d := fun h => (List.nodup_cons.mp all.of_cons.of_cons).1 (by simp [h])
  apply Equiv.ext
  intro z
  have nonEqual : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c :=
    ⟨ab, ac, ad, bc, bd, cd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := nonEqual
  by_cases ha : z = a
  · simp [ha, l, Equiv.Perm.mul_apply, Equiv.swap_apply_def, *]
  · by_cases hb : z = b
    · simp [hb, l, Equiv.Perm.mul_apply, Equiv.swap_apply_def, *]
    · by_cases hc : z = c
      · simp [hc, l, Equiv.Perm.mul_apply, Equiv.swap_apply_def, *]
      · by_cases hd : z = d
        · simp [hd, l, Equiv.Perm.mul_apply, Equiv.swap_apply_def, *]
        · simp [l, Equiv.Perm.mul_apply, Equiv.swap_apply_def, ha, hb, hc, hd]

private theorem disjoint_formPerm_commute {n : Nat} {l r : List (Station n)}
    (disjoint : l.Disjoint r) : Commute l.formPerm r.formPerm := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases h : x ∈ l
  · exact Or.inr (List.formPerm_apply_of_notMem (fun h' => disjoint h h'))
  · exact Or.inl (List.formPerm_apply_of_notMem h)

private theorem doubleBlock_grow_left {n : Nat} (l r : List (Station n))
    (nodup : (l ++ r).Nodup) (even : l.length % 2 = 0) (positive : 0 < l.length)
    (base : ∀ a ∈ l, ∀ b ∈ l, a ≠ b →
      DoubleBlock ([a, b].formPerm * r.formPerm) ([a, b] ++ r).toFinset) :
    DoubleBlock (l.formPerm * r.formPerm) (l ++ r).toFinset := by
  cases l with
  | nil => simp at positive
  | cons a tail =>
    cases tail with
    | nil => simp at even
    | cons b tail =>
      cases tail with
      | nil =>
        have distinct : a ≠ b := fun eq => (List.nodup_cons.mp nodup).1 (by simp [eq])
        exact base a (by simp) b (by simp) distinct
      | cons c tail =>
        let reduced := a :: tail
        have sub : List.Sublist (reduced ++ r) ((a :: b :: c :: tail) ++ r) := by
          exact ((List.Sublist.refl tail).cons c |>.cons b |>.cons_cons a).append_right r
        have nodupReduced := nodup.sublist sub
        have subset : reduced ⊆ a :: b :: c :: tail := by
          intro z h
          rcases List.mem_cons.mp h with hz | hz
          · exact List.mem_cons.mpr (Or.inl hz)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        have previous := doubleBlock_grow_left reduced r nodupReduced (by
          simp only [List.length_cons] at even
          change (tail.length + 1) % 2 = 0
          omega) (by simp [reduced])
          (fun x hx y hy h => base x (subset hx) y (subset hy) h)
        have ha : a ∈ (reduced ++ r).toFinset := by simp [reduced]
        have hb : b ∉ (reduced ++ r).toFinset := by
          intro h
          have notA := (List.nodup_cons.mp nodup).1
          have notB := (List.nodup_cons.mp nodup.of_cons).1
          simp only [List.mem_toFinset, reduced, List.cons_append, List.mem_cons] at h
          rcases h with eq | here
          · exact notA (by simp [eq])
          · exact notB (List.mem_cons_of_mem _ here)
        have hc : c ∉ (reduced ++ r).toFinset := by
          intro h
          have notA := (List.nodup_cons.mp nodup).1
          have notC := (List.nodup_cons.mp nodup.of_cons.of_cons).1
          simp only [List.mem_toFinset, reduced, List.cons_append, List.mem_cons] at h
          rcases h with eq | here
          · exact notA (by simp [eq])
          · exact notC here
        have bc : b ≠ c := fun e => (List.nodup_cons.mp nodup.of_cons).1 (by simp [e])
        have grown := doubleBlock_insert_two previous ha hb hc bc
        have block := list_insert_two a b c tail (List.nodup_append.mp nodup).1
        have peerFixed (z : Station n) (hz : z ∈ a :: b :: c :: tail) : r.formPerm z = z :=
          List.formPerm_apply_of_notMem (fun mem => ((List.nodup_append.mp nodup).2.2 z hz z mem) rfl)
        have commute : r.formPerm * (Equiv.swap a c * Equiv.swap a b) =
            (Equiv.swap a c * Equiv.swap a b) * r.formPerm := by
          rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul r.formPerm,
            peerFixed a (by simp), peerFixed c (by simp), mul_assoc,
            Equiv.mul_swap_eq_swap_mul r.formPerm, peerFixed a (by simp), peerFixed b (by simp),
            ← mul_assoc]
        have eq : (a :: b :: c :: tail).formPerm * r.formPerm =
            (reduced.formPerm * r.formPerm) * (Equiv.swap a c * Equiv.swap a b) := by
          rw [block, mul_assoc, ← commute, ← mul_assoc]
        have sets : ((a :: b :: c :: tail) ++ r).toFinset = insert b (insert c (reduced ++ r).toFinset) := by
          ext z
          simp only [List.mem_toFinset, List.cons_append, List.mem_cons, Finset.mem_insert, reduced]
          tauto
        rw [eq]
        exact sets.symm ▸ grown
termination_by l.length
decreasing_by
  subst_vars
  simp_wf

private theorem even_pair_doubleBlock {n : Nat} (l r : List (Station n))
    (nodup : (l ++ r).Nodup) (lEven : l.length % 2 = 0) (rEven : r.length % 2 = 0)
    (lPos : 0 < l.length) (rPos : 0 < r.length) :
    DoubleBlock (l.formPerm * r.formPerm) (l ++ r).toFinset := by
  have lr := (List.nodup_append'.mp nodup).2.2
  have rl := lr.symm
  have fixedProduct : l.formPerm * r.formPerm = r.formPerm * l.formPerm :=
    (disjoint_formPerm_commute lr).eq
  have swappedSet : (l ++ r).toFinset = (r ++ l).toFinset := by
    rw [List.toFinset_append, List.toFinset_append, Finset.union_comm]
  rw [fixedProduct, swappedSet]
  apply doubleBlock_grow_left r l (List.nodup_append_comm.mp nodup) rEven rPos
  intro c hc d hd cd
  have disjoint : [c, d].Disjoint l := by
    intro z hz
    apply rl
    rcases List.mem_cons.mp hz with rfl | tail
    · exact hc
    · have eq : z = d := by simpa using tail
      exact eq.symm ▸ hd
  rw [(disjoint_formPerm_commute disjoint).eq]
  have eqSet : ([c, d] ++ l).toFinset = (l ++ [c, d]).toFinset := by
    rw [List.toFinset_append, List.toFinset_append, Finset.union_comm]
  rw [eqSet]
  have pairNodup : [c, d].Nodup := by simp [cd]
  apply doubleBlock_grow_left l [c, d]
    (List.Nodup.append (List.nodup_append.mp nodup).1 pairNodup disjoint.symm) lEven lPos
  intro a ha b hb ab
  have pair : [a, b].Nodup := by simp [ab]
  have disj : [a, b].Disjoint [c, d] := by
    intro z hz hz'
    have hl : z ∈ l := by
      rcases List.mem_cons.mp hz with rfl | tail
      · exact ha
      · have eq : z = b := by simpa using tail
        exact eq.symm ▸ hb
    exact disjoint hz' hl
  exact even_pair_base a b c d (pair.append pairNodup disj)

private theorem doubleBlock_empty {n : Nat} {p : Equiv.Perm (Station n)}
    (h : DoubleBlock p ∅) : p = 1 := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  have u1 : u = 1 := Equiv.ext fun x => hu.1 x (by simp)
  have v1 : v = 1 := Equiv.ext fun x => hv.1 x (by simp)
  simp [u1, v1]

private theorem doubleBlock_union {n : Nat} {p q : Equiv.Perm (Station n)}
    {s t : Finset (Station n)} (hu : DoubleBlock p s) (hv : DoubleBlock q t)
    (separate : Disjoint s t) : DoubleBlock (p * q) (s ∪ t) := by
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · exact doubleBlock_join hu hv separate hs.choose_spec ht.choose_spec
    · have e := Finset.not_nonempty_iff_eq_empty.mp ht
      subst t
      simpa [doubleBlock_empty hv] using hu
  · have e := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simpa [doubleBlock_empty hu] using hv

private theorem sign_list_cycle {n : Nat} (l : List (Station n)) (nodup : l.Nodup) :
    Equiv.Perm.sign l.formPerm = (-1 : ℤˣ) ^ (l.length - 1) := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      have different : a ≠ b := fun eq => (List.nodup_cons.mp nodup).1 (by simp [eq])
      rw [List.formPerm_cons_cons, map_mul, Equiv.Perm.sign_swap different, ih nodup.of_cons]
      simp [pow_succ', Nat.add_comm]

private theorem sign_odd_list_cycle {n : Nat} (l : List (Station n)) (nodup : l.Nodup)
    (odd : l.length % 2 ≠ 0) : Equiv.Perm.sign l.formPerm = 1 := by
  rw [sign_list_cycle l nodup]
  have even : Even (l.length - 1) := Nat.even_iff.mpr (by omega)
  exact even.neg_one_pow

private theorem sign_even_list_cycle {n : Nat} (l : List (Station n)) (nodup : l.Nodup)
    (even : l.length % 2 = 0) (nonempty : l ≠ []) : Equiv.Perm.sign l.formPerm = -1 := by
  rw [sign_list_cycle l nodup]
  have positive := List.length_pos_iff.mpr nonempty
  have odd : Odd (l.length - 1) := Nat.odd_iff.mpr (by omega)
  exact odd.neg_one_pow

private theorem list_odd_doubleBlock {n : Nat} (l : List (Station n)) (nodup : l.Nodup)
    (odd : l.length % 2 ≠ 0) : DoubleBlock l.formPerm l.toFinset := by
  have cycle : l.formPerm.IsCycleOn l.toFinset := by
    simpa only [List.coe_toFinset] using nodup.isCycleOn_formPerm
  apply odd_doubleBlock cycle (list_block l nodup).1
  rw [List.toFinset_card_of_nodup nodup]
  exact Nat.odd_iff.mpr (by omega)

private def blockProduct {n : Nat} (blocks : List (List (Station n))) :
    Equiv.Perm (Station n) := (blocks.map List.formPerm).prod

private theorem flatten_disj_of_pairwise {n : Nat} {l : List (Station n)}
    {blocks : List (List (Station n))} (h : ∀ x ∈ blocks, l.Disjoint x) :
    Disjoint l.toFinset blocks.flatten.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz rest
  have mem : z ∈ blocks.flatten := List.mem_toFinset.mp rest
  obtain ⟨block, inList, inBlock⟩ := List.mem_flatten.mp mem
  exact h block inList (List.mem_toFinset.mp hz) inBlock

private theorem sign_all_odd_blocks {n : Nat} (blocks : List (List (Station n)))
    (valid : ∀ l ∈ blocks, l.Nodup) (odd : ∀ l ∈ blocks, l.length % 2 ≠ 0) :
    Equiv.Perm.sign (blockProduct blocks) = 1 := by
  induction blocks with
  | nil => simp [blockProduct]
  | cons head rest ih =>
    change Equiv.Perm.sign (head.formPerm * blockProduct rest) = 1
    rw [map_mul, sign_odd_list_cycle head (valid _ (by simp)) (odd _ (by simp)),
      ih (fun l hl => valid l (List.mem_cons_of_mem _ hl))
        (fun l hl => odd l (List.mem_cons_of_mem _ hl)), mul_one]

private theorem even_blocks_doubleBlock {n : Nat} (blocks : List (List (Station n)))
    (valid : ∀ l ∈ blocks, l.Nodup ∧ l ≠ []) (disjoint : blocks.Pairwise List.Disjoint)
    (even : Equiv.Perm.sign (blockProduct blocks) = 1) :
    DoubleBlock (blockProduct blocks) blocks.flatten.toFinset := by
  classical
  cases blocks with
  | nil =>
    refine ⟨1, 1, by simp [blockProduct], ?_⟩
    have empty : BlockCycle (ofEquiv (1 : Equiv.Perm (Station n))) ∅ := by
      refine ⟨fun _ _ => rfl, ?_⟩
      simp
    exact ⟨empty, empty⟩
  | cons head rest =>
    obtain ⟨headNodup, headNonempty⟩ := valid head (by simp)
    have disjointHead := (List.pairwise_cons.mp disjoint).1
    have disjointTail := (List.pairwise_cons.mp disjoint).2
    have validTail (l : List (Station n)) (h : l ∈ rest) := valid l (List.mem_cons_of_mem _ h)
    change Equiv.Perm.sign (head.formPerm * blockProduct rest) = 1 at even
    by_cases headEven : head.length % 2 = 0
    · have tailOdd : Equiv.Perm.sign (blockProduct rest) = -1 := by
        rw [map_mul, sign_even_list_cycle head headNodup headEven headNonempty] at even
        have eq := congrArg (fun u : ℤˣ => (-1) * u) even
        simpa [← mul_assoc] using eq
      have partner : ∃ l ∈ rest, l.length % 2 = 0 := by
        by_contra h
        push Not at h
        have good := sign_all_odd_blocks rest (fun l h => (validTail l h).1) h
        rw [good] at tailOdd
        norm_num at tailOdd
      obtain ⟨mate, mateMem, mateEven⟩ := partner
      let remainder := rest.erase mate
      have perm : rest.Perm (mate :: remainder) := List.perm_cons_erase mateMem
      have permAll := perm.cons head
      have reordered : blockProduct (head :: rest) = blockProduct (head :: mate :: remainder) := by
        exact (permAll.map List.formPerm).prod_eq'
          (List.pairwise_map.mpr (disjoint.imp fun h => disjoint_formPerm_commute h))
      have restPairwise : (head :: mate :: remainder).Pairwise List.Disjoint :=
        (permAll.pairwise_iff (fun h => h.symm)).mp disjoint
      have headMate : head.Disjoint mate := (List.pairwise_cons.mp restPairwise).1 _ (by simp)
      have tailDisjoint := List.pairwise_cons.mp (List.pairwise_cons.mp restPairwise).2
      have nextValid (l : List (Station n)) (h : l ∈ remainder) :
          l.Nodup ∧ l ≠ [] :=
        validTail l (perm.symm.subset (List.mem_cons_of_mem _ h))
      obtain ⟨mateNodup, mateNonempty⟩ := validTail mate mateMem
      have tailEven : Equiv.Perm.sign (blockProduct remainder) = 1 := by
        have eq : Equiv.Perm.sign (blockProduct (head :: rest)) = 1 := even
        rw [reordered] at eq
        change Equiv.Perm.sign (head.formPerm * (mate.formPerm * blockProduct remainder)) = 1 at eq
        rw [map_mul, map_mul, sign_even_list_cycle head headNodup headEven headNonempty,
          sign_even_list_cycle mate mateNodup mateEven mateNonempty] at eq
        simpa [← mul_assoc] using eq
      have smaller : remainder.length < (head :: rest).length := by
        have lengths := perm.length_eq
        simp only [List.length_cons] at lengths ⊢
        omega
      have next := even_blocks_doubleBlock remainder nextValid tailDisjoint.2 tailEven
      have pair := even_pair_doubleBlock head mate (headNodup.append mateNodup headMate)
        headEven mateEven (List.length_pos_iff.mpr headNonempty) (List.length_pos_iff.mpr mateNonempty)
      have subset : Disjoint (head ++ mate).toFinset remainder.flatten.toFinset := by
        rw [List.toFinset_append, Finset.disjoint_union_left]
        exact ⟨flatten_disj_of_pairwise (fun z hz =>
          (List.pairwise_cons.mp restPairwise).1 z (List.mem_cons_of_mem _ hz)),
          flatten_disj_of_pairwise tailDisjoint.1⟩
      have joined := doubleBlock_union pair next subset
      have sites : (head :: rest).flatten.toFinset =
          (head ++ mate).toFinset ∪ remainder.flatten.toFinset := by
        ext z
        simp only [List.mem_toFinset, Finset.mem_union, List.mem_append, List.mem_flatten]
        constructor
        · rintro ⟨l, member, inside⟩
          rcases List.mem_cons.mp (permAll.subset member) with rfl | tail
          · exact Or.inl (Or.inl inside)
          · rcases List.mem_cons.mp tail with rfl | rest
            · exact Or.inl (Or.inr inside)
            · exact Or.inr ⟨l, rest, inside⟩
        · rintro (mem | ⟨l, here, there⟩)
          · rcases mem with h | h
            · exact ⟨head, by simp, h⟩
            · exact ⟨mate, List.mem_cons_of_mem _ mateMem, h⟩
          · exact ⟨l, permAll.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here)), there⟩
      rw [reordered, sites]
      simpa only [blockProduct, List.map_cons, List.prod_cons, ← mul_assoc] using joined
    · have restEven : Equiv.Perm.sign (blockProduct rest) = 1 := by
        rw [map_mul, sign_odd_list_cycle head headNodup headEven, one_mul] at even
        exact even
      have next := even_blocks_doubleBlock rest validTail disjointTail restEven
      have together := doubleBlock_union (list_odd_doubleBlock head headNodup headEven) next
        (flatten_disj_of_pairwise disjointHead)
      simpa only [blockProduct, List.map_cons, List.prod_cons, List.flatten_cons, List.toFinset_append]
        using together
termination_by blocks.length
decreasing_by
  all_goals subst_vars
  · exact smaller
  · simp_wf

private theorem permutation_cycle_lists {n : Nat} (p : Equiv.Perm (Station n)) :
    ∃ blocks : List (List (Station n)), blockProduct blocks = p ∧
      (∀ l ∈ blocks, l.Nodup ∧ l ≠ []) ∧ blocks.Pairwise List.Disjoint ∧
      blocks.flatten.toFinset = Finset.univ := by
  classical
  let cycles := p.cycleFactorsFinset.toList
  have spec : (∀ c ∈ cycles, c.IsCycle) ∧ cycles.Pairwise Equiv.Perm.Disjoint ∧ cycles.prod = p :=
    (Equiv.Perm.cycleFactorsFinset_eq_list_toFinset (Finset.nodup_toList _)).mp
      (Finset.toList_toFinset _).symm
  let entries (c : Equiv.Perm (Station n)) :=
    if h : c.IsCycle then c.toList (Classical.choose h.nonempty_support) else []
  have reconstruct (c : Equiv.Perm (Station n)) (hc : c.IsCycle) : (entries c).formPerm = c := by
    simp only [entries, dite_eq_left hc, Equiv.Perm.formPerm_toList,
      hc.cycleOf_eq (Equiv.Perm.mem_support.mp (Classical.choose_spec hc.nonempty_support))]
  have nodupEntries (c : Equiv.Perm (Station n)) (hc : c.IsCycle) : (entries c).Nodup := by
    simp only [entries, dite_eq_left hc, Equiv.Perm.nodup_toList]
  have nonemptyEntries (c : Equiv.Perm (Station n)) (hc : c.IsCycle) : entries c ≠ [] := by
    simp only [entries, dite_eq_left hc]
    exact fun h => (Equiv.Perm.toList_eq_nil_iff.mp h) (Classical.choose_spec hc.nonempty_support)
  have members (c : Equiv.Perm (Station n)) (hc : c.IsCycle) (z : Station n) :
      z ∈ entries c ↔ z ∈ c.support := by
    simp only [entries, dite_eq_left hc, Equiv.Perm.mem_toList_iff]
    have start := Classical.choose_spec hc.nonempty_support
    exact ⟨fun h => h.1.mem_support_iff.mp h.2,
      fun h => ⟨hc.sameCycle (Equiv.Perm.mem_support.mp start) (Equiv.Perm.mem_support.mp h), start⟩⟩
  have supportMem (c : Equiv.Perm (Station n)) (z : Station n)
      (h : z ∈ entries c) : z ∈ c.support := by
    by_cases hc : c.IsCycle
    · exact (members c hc z).mp h
    · simp [entries, hc] at h
  let fixed := (Finset.univ.filter fun x => p x = x).toList
  let singles := fixed.map fun x => [x]
  let blocks := cycles.map entries ++ singles
  have productCycles : blockProduct (cycles.map entries) = p := by
    unfold blockProduct
    rw [List.map_map]
    have eq : cycles.map (List.formPerm ∘ entries) = cycles := by
      calc
        _ = cycles.map id := List.map_congr_left (fun c hc => reconstruct c (spec.1 c hc))
        _ = cycles := List.map_id _
    rw [eq, spec.2.2]
  have productSingles : blockProduct singles = 1 := by
    unfold blockProduct singles
    rw [List.map_map]
    simp [Function.comp_def]
  have product : blockProduct blocks = p := by
    change blockProduct (cycles.map entries ++ singles) = _
    have combine (l r : List (List (Station n))) :
        blockProduct (l ++ r) = blockProduct l * blockProduct r := by simp [blockProduct]
    rw [combine, productCycles, productSingles, mul_one]
  have valid (l : List (Station n)) (h : l ∈ blocks) : l.Nodup ∧ l ≠ [] := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact ⟨nodupEntries c (spec.1 c hc), nonemptyEntries c (spec.1 c hc)⟩
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
      simp
  have disjoint : blocks.Pairwise List.Disjoint := by
    apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · apply List.pairwise_map.mpr (spec.2.1.imp ?_)
      intro c d h z hz hd
      exact Finset.disjoint_left.mp h.disjoint_support (supportMem c z hz) (supportMem d z hd)
    · apply List.pairwise_map.mpr
      have fixedNodup : fixed.Nodup := Finset.nodup_toList _
      exact fixedNodup.imp (fun h => by simpa [List.disjoint_iff_ne] using Ne.symm h)
    · intro l hl r hr z hz hz'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      have eq : z = w := by simpa using hz'
      have saved : p w = w := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
      have moved := Equiv.Perm.mem_cycleFactorsFinset_support_le (Finset.mem_toList.mp hc)
        (supportMem c z hz)
      exact (Equiv.Perm.mem_support.mp moved) (eq.symm ▸ saved)
  have all : blocks.flatten.toFinset = Finset.univ := by
    ext z
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_flatten]
    by_cases moved : z ∈ p.support
    · obtain ⟨c, hc, hz⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp moved
      have hc' : c ∈ cycles := Finset.mem_toList.mpr hc
      exact ⟨entries c, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc', rfl⟩),
        (members c (spec.1 c hc') z).mpr hz⟩
    · have pin := Equiv.Perm.notMem_support.mp moved
      have mem : z ∈ fixed := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pin⟩)
      exact ⟨[z], List.mem_append_right _ (List.mem_map.mpr ⟨z, mem, rfl⟩), by simp⟩
  exact ⟨blocks, product, valid, disjoint, all⟩

theorem even_full_cycle_factorization (n : Nat) (p : Equiv.Perm (Station n))
    (even : Equiv.Perm.sign p = 1) :
    ∃ u v : Equiv.Perm (Station n), p = u * v ∧
      (∀ a b, u.SameCycle a b) ∧ (∀ a b, v.SameCycle a b) := by
  obtain ⟨blocks, product, valid, disjoint, all⟩ := permutation_cycle_lists p
  have factors := even_blocks_doubleBlock blocks valid disjoint (product.symm ▸ even)
  rw [product, all] at factors
  obtain ⟨u, v, eq, uBlock, vBlock⟩ := factors
  refine ⟨u, v, eq, fun a b => ?_, fun a b => ?_⟩
  · exact (sameOrbit_iff_sameCycle (ofEquiv u) a b).mp (uBlock.2 a (Finset.mem_univ _) b (Finset.mem_univ _))
  · exact (sameOrbit_iff_sameCycle (ofEquiv v) a b).mp (vBlock.2 a (Finset.mem_univ _) b (Finset.mem_univ _))

end RingSpec

theorem twoRingRepair : RingSpec.statement :=
  RingSpec.statement_of_even_full_cycle_factorization RingSpec.even_full_cycle_factorization

#print axioms twoRingRepair

#print axioms RingSpec.legalReplay_protected
#print axioms RingSpec.repair_of_protected_target
#print axioms RingSpec.repair_sign
#print axioms RingSpec.repair_swap_parity
#print axioms RingSpec.repair_original_cycles_le_swaps_add_two
#print axioms RingSpec.unmixed_swaps_lower
#print axioms RingSpec.mixed_swaps_lower
#print axioms RingSpec.repair_boundary_editable
#print axioms RingSpec.repair_cycle_escape
#print axioms RingSpec.repair_cycle_editable
#print axioms RingSpec.mixedPins_necessary
#print axioms RingSpec.unmixedPins_necessary
#print axioms RingSpec.mixed_changed_lower
#print axioms RingSpec.unmixed_changed_lower
#print axioms RingSpec.changed_le_twice_swaps
#print axioms RingSpec.unmixed_optimal_of_pins
#print axioms RingSpec.unmixed_feasible_iff
#print axioms RingSpec.repair_of_protected_target_exact_length
#print axioms RingSpec.mixed_feasible_iff
#print axioms RingSpec.mixed_changed_attained
#print axioms RingSpec.mixed_optimal_of_boundary_repair
#print axioms RingSpec.compressedReturnA_orbit
#print axioms RingSpec.indexedReturn_cycle_count
#print axioms RingSpec.indexedReturn_sign
#print axioms RingSpec.corrected_return
#print axioms RingSpec.rewiredMiddle_compression
#print axioms RingSpec.rewiredMiddle_joined
#print axioms RingSpec.statement_of_even_full_cycle_factorization
