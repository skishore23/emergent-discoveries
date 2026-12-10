import BoundingScaleSpec
import Mathlib.SetTheory.Cardinal.Basic

namespace TopologyChallenge.BernerJuhasz

open Set Cardinal Ordinal

theorem EventuallyLe.trans {f g h : ℕ → ℕ} (hfg : EventuallyLe f g) (hgh : EventuallyLe g h) :
    EventuallyLe f h := by
  obtain ⟨N, hN⟩ := hfg
  obtain ⟨M, hM⟩ := hgh
  exact ⟨max N M, fun n hn => (hN n ((le_max_left N M).trans hn)).trans
    (hM n ((le_max_right N M).trans hn))⟩

private def bounded (A : Set (ℕ → ℕ)) : Prop :=
  ∃ h : ℕ → ℕ, ∀ f ∈ A, EventuallyLe f h

private theorem univ_unbounded : ¬ bounded univ := by
  rintro ⟨h, hh⟩
  obtain ⟨N, hN⟩ := hh (fun n => h n + 1) (mem_univ _)
  exact Nat.not_succ_le_self (h N) (hN N le_rfl)

private theorem countable_family_bound (f : ℕ → ℕ → ℕ) :
    ∃ h, ∀ r, EventuallyLe (f r) h := by
  refine ⟨fun n => (Finset.range (n + 1)).sup (fun r => f r n), fun r => ⟨r, ?_⟩⟩
  intro n hn
  exact Finset.le_sup (f := fun i => f i n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

private def raise (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + 1 + (Finset.range (n + 1)).sup h

private theorem raise_strict (h : ℕ → ℕ) : StrictMono (raise h) := by
  intro n m hnm
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right hnm 1)
    (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hnm.le 1)))

private theorem below_raise (h : ℕ → ℕ) (n : ℕ) : h n ≤ raise h n :=
  (Finset.le_sup (f := h) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans (Nat.le_add_left _ _)

theorem boundingScale : boundingScaleStatement := by
  classical
  let sizes : Set Cardinal := {c | ∃ A : Set (ℕ → ℕ), ¬ bounded A ∧ #A = c}
  have hn : sizes.Nonempty := ⟨#(univ : Set (ℕ → ℕ)), univ, univ_unbounded, rfl⟩
  let b := WellFoundedLT.min sizes hn
  obtain ⟨A, hA, hbA⟩ := wellFounded_lt.min_mem sizes hn
  have small (B : Set (ℕ → ℕ)) (hB : #B < b) : bounded B := by
    by_contra hBad
    exact wellFounded_lt.not_lt_min sizes (x := #B) ⟨B, hBad, rfl⟩ hB
  let ι := b.ord.ToType
  have hi : #ι = b := (Cardinal.mk_toType _).trans (card_ord b)
  let e : ι ≃ A := (Cardinal.eq.mp (hi.trans hbA.symm)).some
  have initial (j : ι) (f : Iio j → ℕ → ℕ) : ∃ h, ∀ i, EventuallyLe (f i) h := by
    have hj : #(Iio j) < b := by
      have ht : (Cardinal.ord #ι) = typeLT ι := by
        rw [hi]
        exact (Ordinal.type_toType _).symm
      exact (Cardinal.mk_Iio_lt j ht).trans_le hi.le
    obtain ⟨h, hh⟩ := small (range f) (mk_range_le.trans_lt hj)
    exact ⟨h, fun i => hh _ (mem_range_self i)⟩
  let step (j : ι) (prev : ∀ i : ι, i < j → ℕ → ℕ) : ℕ → ℕ :=
    let h := (initial j (fun i => prev i i.property)).choose
    raise (fun n => max (h n) ((e j).val n))
  let g : ι → ℕ → ℕ := wellFounded_lt.fix step
  have unfold_g (j : ι) : g j = step j (fun i _ => g i) := wellFounded_lt.fix_eq step j
  have dominates (j : ι) : EventuallyLe (e j).val (g j) := by
    rw [unfold_g]
    unfold step
    exact ⟨0, fun n _ => (le_max_right _ _).trans (below_raise (fun m =>
      max ((initial j (fun i : Iio j => g i)).choose m) ((e j).val m)) n)⟩
  have grows {i j : ι} (hij : i ≤ j) : EventuallyLe (g i) (g j) := by
    rcases hij.lt_or_eq with hlt | rfl
    · conv_rhs => rw [unfold_g]
      have hp := (initial j (fun s : Iio j => g s)).choose_spec ⟨i, hlt⟩
      apply hp.trans
      unfold step
      exact ⟨0, fun n _ => (le_max_left _ _).trans (below_raise (fun m =>
        max ((initial j (fun i : Iio j => g i)).choose m) ((e j).val m)) n)⟩
    · exact ⟨0, fun _ _ => le_rfl⟩
  have unbounded (h : ℕ → ℕ) : ∃ j, ¬ EventuallyLe (g j) h := by
    by_contra! hBound
    apply hA
    refine ⟨h, fun f hf => ?_⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨f, hf⟩
    have hfg := dominates j
    rw [hj] at hfg
    exact hfg.trans (hBound j)
  refine ⟨ι, inferInstance, ⟨⟨wellFounded_lt, g, ?_, ?_, grows, unbounded, ?_, initial⟩⟩⟩
  · intro j
    rw [unfold_g]
    exact raise_strict _
  · intro j n
    rw [unfold_g]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _)
  · intro f
    by_contra! h
    obtain ⟨k, hk⟩ := countable_family_bound (fun r => g (f r))
    obtain ⟨j, hj⟩ := unbounded k
    obtain ⟨r, hr⟩ := h j
    exact hj ((grows hr.le).trans (hk r))

#print axioms boundingScale

end TopologyChallenge.BernerJuhasz
