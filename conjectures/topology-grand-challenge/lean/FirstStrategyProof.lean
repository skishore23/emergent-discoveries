import FirstStrategySpec
import GameReductionProof
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

namespace TopologyChallenge.BernerJuhasz

open Set Function

variable {X : Type} [TopologicalSpace X]

noncomputable def replyPoint [Nonempty X] (move : DenseMove X) (x : X) :
    {y : X // y ∈ move.val} := by
  classical
  exact if h : x ∈ move.val then ⟨x, h⟩ else
    ⟨Classical.choose move.prop.nonempty, Classical.choose_spec move.prop.nonempty⟩

noncomputable def firstHistory [Nonempty X] (strategy : FirstStrategy X) :
    List X → List (Round X)
  | [] => []
  | x :: previous =>
    let past := firstHistory strategy previous
    past ++ [⟨strategy past, replyPoint (strategy past) x⟩]

def timedTrace (next : ℕ → List X → X) : ℕ → List X
  | 0 => []
  | n + 1 => next n (timedTrace next n) :: timedTrace next n

theorem history_firstTrace [Nonempty X] (strategy : FirstStrategy X)
    (next : ℕ → List X → X) (n : ℕ) :
    history (fun k =>
      let labels := timedTrace next k
      let move := strategy (firstHistory strategy labels)
      ⟨move, replyPoint move (next k labels)⟩) n =
      firstHistory strategy (timedTrace next n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history, List.ofFn_succ_last]
    change history (fun k =>
      let labels := timedTrace next k
      let move := strategy (firstHistory strategy labels)
      ⟨move, replyPoint move (next k labels)⟩) n ++
      [⟨strategy (firstHistory strategy (timedTrace next n)),
        replyPoint (strategy (firstHistory strategy (timedTrace next n)))
          (next n (timedTrace next n))⟩] = _
    rw [ih]
    rfl

theorem firstDefeat : firstDefeatStatement := by
  classical
  intro X _ _ _ denseSequences alpha strategy
  obtain ⟨enumerateHistories, coversHistories⟩ := exists_surjective_nat (List X)
  obtain ⟨enumeratePoints, coversPoints⟩ := exists_surjective_nat X
  obtain ⟨index, hIndex⟩ := exists_injective_nat X
  let moveAt (past : List X) := strategy (firstHistory strategy past)
  have allSequences (x : X) (n : ℕ) :=
    denseSequences (moveAt (enumerateHistories n)) x
  choose sequences hSubset hInfinite hLimit using allSequences
  have oneSet (x : X) := alpha x (sequences x) (fun k => ⟨hInfinite x k, hLimit x k⟩)
  choose common hConverges hIntersects using oneSet
  have intersectAt (x : X) (past : List X) : (common x ∩ (moveAt past).val).Infinite := by
    obtain ⟨k, hk⟩ := coversHistories past
    rw [← hk]
    exact (hIntersects x k).mono (inter_subset_inter_right _ (hSubset x k))
  let target (n : ℕ) := enumeratePoints (Nat.unpair n).1
  have canReply (n : ℕ) (past : List X) :
      ∃ x, x ∈ common (target n) ∧ x ∈ (moveAt past).val ∧ n ≤ index x := by
    have lowFinite : (index ⁻¹' {m : ℕ | m < n}).Finite :=
      (finite_lt_nat n).preimage hIndex.injOn
    obtain ⟨x, hx⟩ := ((intersectAt (target n) past).sdiff lowFinite).nonempty
    exact ⟨x, hx.1.1, hx.1.2, Nat.le_of_not_gt hx.2⟩
  let next (n : ℕ) (past : List X) := Classical.choose (canReply n past)
  have hNext (n : ℕ) (past : List X) :
      next n past ∈ common (target n) ∧ next n past ∈ (moveAt past).val ∧ n ≤ index (next n past) :=
    Classical.choose_spec (canReply n past)
  let play (n : ℕ) : Round X :=
    let past := timedTrace next n
    let move := moveAt past
    ⟨move, replyPoint move (next n past)⟩
  refine ⟨play, ?_, ?_⟩
  · intro n
    have h := history_firstTrace strategy next n
    change history play n = _ at h
    rw [h]
  · apply dense_iff_inter_open.mpr
    intro U hOpen hNonempty
    obtain ⟨x, hx⟩ := hNonempty
    obtain ⟨i, hi⟩ := coversPoints x
    obtain ⟨bound, hBound⟩ := ((hConverges x U hOpen hx).image index).bddAbove
    let n := Nat.pair i (bound + 1)
    have hTarget : target n = x := by
      simp [target, n, Nat.unpair_pair, hi]
    let chosen := next n (timedTrace next n)
    have chosenIn : chosen ∈ common x := by
      rw [← hTarget]
      exact (hNext n (timedTrace next n)).1
    have hAbove : bound + 1 ≤ index chosen :=
      (Nat.right_le_pair i (bound + 1)).trans (hNext n (timedTrace next n)).2.2
    have hIn : chosen ∈ U := by
      by_contra hNot
      have hLe : index chosen ≤ bound := hBound ⟨chosen, ⟨chosenIn, hNot⟩, rfl⟩
      exact (Nat.not_succ_le_self bound) (hAbove.trans hLe)
    have played : (play n).snd.val = chosen := by
      change (replyPoint (moveAt (timedTrace next n)) chosen).val = chosen
      unfold replyPoint
      rw [dite_eq_left (hNext n (timedTrace next n)).2.1]
    exact ⟨chosen, hIn, ⟨n, played⟩⟩

theorem conditionalGame : conditionalGameStatement := by
  intro X _ _ _ denseSequences alpha noPi
  exact ⟨firstDefeat X denseSequences alpha, secondDefeat X noPi⟩

#print axioms firstDefeat
#print axioms conditionalGame

end TopologyChallenge.BernerJuhasz
