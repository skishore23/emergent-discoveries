import ScaleDiagonalSpec
import BoundingScaleProof
import Mathlib.Data.Finset.Max

namespace TopologyChallenge.BernerJuhasz

open Set

theorem scaleRestriction : scaleRestrictionStatement := by
  classical
  intro ι order s p D h hD
  have hImage : (p '' D).Infinite := hD.image p.injective.injOn
  have above (k : ℕ) : ∃ m, m ∈ p '' D ∧ k ≤ m := by
    obtain ⟨m, hm, hk⟩ := hImage.exists_gt k
    exact ⟨m, hm, hk.le⟩
  let next (k : ℕ) := (above k).choose
  let bound (k : ℕ) := h (Function.invFun p (next k))
  obtain ⟨i, hi⟩ := s.unbounded bound
  refine ⟨i, ?_⟩
  by_contra hfin
  have hfin' : ({n | n ∈ D ∧ h n < s.g i (p n)} : Set ℕ).Finite := Set.not_infinite.mp hfin
  obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.mp (hfin'.image p)
  apply hi
  refine ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨n, hnD, hn⟩ := (above k).choose_spec.1
  have hkn : k ≤ p n := hn ▸ (above k).choose_spec.2
  have hle : s.g i (p n) ≤ h n := by
    by_contra! hlt
    exact (Nat.not_succ_le_self N) ((hk.trans hkn).trans (hN ⟨n, ⟨hnD, hlt⟩, rfl⟩))
  have hpn : p n = next k := hn
  have heq : Function.invFun p (next k) = n := by
    rw [← hpn, Function.leftInverse_invFun p.injective n]
  exact ((s.inc i).monotone hkn).trans (heq ▸ hle)

private theorem initial_le_bound {ι : Type} [LinearOrder ι] (s : BoundingScale ι)
    (threshold : ι → ℕ → ℕ) (i : ι) : ∃ H, ∀ j ≤ i, EventuallyLe (threshold j) H := by
  obtain ⟨j, hj⟩ := s.unbounded (s.g i)
  have hij : i < j := lt_of_not_ge (fun h => hj (s.grows h))
  obtain ⟨H, hH⟩ := s.initialBound j (fun a => threshold a)
  exact ⟨H, fun a ha => hH ⟨a, ha.trans_lt hij⟩⟩

theorem scaleDiagonal : scaleDiagonalStatement := by
  classical
  intro ι order s p levels threshold hlevels
  choose H hH using initial_le_bound s threshold
  have big (i : ι) (n : ℕ) : ∃ m ∈ levels n, H i n ≤ m := by
    obtain ⟨m, hm, hgt⟩ := (hlevels n).exists_gt (H i n)
    exact ⟨m, hm, hgt.le⟩
  choose a haLevel haBig using big
  let State := ι × {D : Set ℕ // D.Infinite}
  have next (t : State) : ∃ j,
      {n ∈ t.2.val | a t.1 n < s.g j (p n)}.Infinite :=
    scaleRestriction s p t.2.val (a t.1) t.2.property
  obtain ⟨first, _⟩ := s.unbounded (fun _ => 0)
  let step (t : State) : State :=
    ⟨(next t).choose, ⟨_, (next t).choose_spec⟩⟩
  let stage : ℕ → State := Nat.rec ⟨first, ⟨univ, infinite_univ⟩⟩ (fun _ t => step t)
  let β (l : ℕ) := (stage l).1
  let D (l : ℕ) := (stage l).2.val
  have dnext (l n : ℕ) :
      n ∈ D (l + 1) ↔ n ∈ D l ∧ a (β l) n < s.g (β (l + 1)) (p n) := Iff.rfl
  have nested : Antitone D :=
    antitone_nat_of_succ_le (fun l n hn => ((dnext l n).mp hn).1)
  let upper : Set ι := {j | ∀ l, β l ≤ j}
  have upper_ne : upper.Nonempty := s.countablyBounded β
  let δ := s.wellFounded.min upper upper_ne
  have δupper : ∀ l, β l ≤ δ := s.wellFounded.min_mem upper upper_ne
  have near (i : ι) (hi : i < δ) : ∃ l, i ≤ β l := by
    by_contra! hn
    exact s.wellFounded.not_lt_min upper (x := i) (fun l => (hn l).le) hi
  let B (l : ℕ) := {n ∈ D (l + 1) | s.g (β (l + 1)) (p n) ≤ s.g δ (p n)}
  have infiniteB (l : ℕ) : (B l).Infinite := by
    obtain ⟨N, hN⟩ := s.grows (δupper (l + 1))
    have hsmall := (finite_Iio N).preimage_embedding p
    refine (((stage (l + 1)).2.property).sdiff hsmall).mono ?_
    exact fun n hn => ⟨hn.1, hN (p n) (le_of_not_gt hn.2)⟩
  have advance (l m : ℕ) : ∃ n ∈ B l, m < n := (infiniteB l).exists_gt m
  let row : ℕ → ℕ :=
    Nat.rec (advance 0 0).choose (fun l r => (advance (l + 1) r).choose)
  have hrow (l : ℕ) : row l ∈ B l := by
    cases l with
    | zero => exact (advance 0 0).choose_spec.1
    | succ l => exact (advance (l + 1) (row l)).choose_spec.1
  have rowMono : StrictMono row :=
    strictMono_nat_of_lt_succ (fun l => (advance (l + 1) (row l)).choose_spec.2)
  have rowLarge (l : ℕ) : l ≤ row l := by
    induction l with
    | zero => exact Nat.zero_le _
    | succ l ih => exact Nat.succ_le_of_lt (ih.trans_lt (rowMono (Nat.lt_succ_self l)))
  let C (l : ℕ) := (Finset.range (s.g δ (p (row l)))).filter (fun v => v ∈ levels (row l))
  have hCand (l : ℕ) : a (β l) (row l) ∈ C l := by
    have hnext := (dnext l (row l)).1 (hrow l).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.2 (hnext.2.trans_le (hrow l).2), haLevel _ _⟩
  let value (l : ℕ) := (C l).max' ⟨_, hCand l⟩
  refine ⟨δ, row, value, rowMono, ?_, ?_⟩
  · intro l
    obtain ⟨hcut, hlevel⟩ := Finset.mem_filter.mp ((C l).max'_mem ⟨_, hCand l⟩)
    exact ⟨hlevel, Finset.mem_range.mp hcut⟩
  · intro i hi
    obtain ⟨r, hr⟩ := near i hi
    obtain ⟨N, hN⟩ := hH (β r) i hr
    obtain ⟨M, hM⟩ := s.grows (δupper (r + 1))
    obtain ⟨P, hP⟩ := Set.finite_iff_bddAbove.mp ((finite_Iio M).preimage_embedding p)
    refine ⟨max (max r N) (P + 1), fun l hl => ?_⟩
    have hrl : r ≤ l := (le_max_left r N).trans ((le_max_left _ _).trans hl)
    have hNl : N ≤ row l :=
      (le_max_right r N).trans ((le_max_left _ _).trans (hl.trans (rowLarge l)))
    have hlM : M ≤ p (row l) := by
      by_contra! hbad
      exact (Nat.not_succ_le_self P)
        (((le_max_right _ _).trans (hl.trans (rowLarge l))).trans (hP hbad))
    have hgood := (dnext r (row l)).mp
      (nested (Nat.succ_le_succ hrl) (hrow l).1)
    have hmem : a (β r) (row l) ∈ C l :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hgood.2.trans_le (hM (p (row l)) hlM)), haLevel _ _⟩
    exact (hN (row l) hNl).trans ((haBig _ _).trans (Finset.le_max' _ _ hmem))

#print axioms scaleRestriction
#print axioms scaleDiagonal

end TopologyChallenge.BernerJuhasz
