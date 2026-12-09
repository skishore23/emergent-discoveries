import ProximalSpec
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TopologyChallenge

private theorem start_succ (n : ℕ) : start (n + 1) = 4 * start n := by
  unfold start
  rw [pow_succ]
  ring

private theorem start_bound (n : ℕ) : 4 * ((n : ℝ) + 1)^2 ≤ start n := by
  induction n with
  | zero => norm_num [start]
  | succ n ih =>
      rw [start_succ]
      push_cast
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith [sq_nonneg (n : ℝ)]

private theorem gap_left (n : ℕ) :
    blockEnd n + ((n : ℝ) + 1) ≤ movedStart n := by
  have hb := start_bound n
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold blockEnd movedStart
  nlinarith [sq_nonneg (n : ℝ)]

private theorem gap_right (n : ℕ) :
    movedEnd n + ((n : ℝ) + 1) ≤ start (n + 1) := by
  have hb := start_bound n
  have hn : 0 ≤ (n : ℝ) := by positivity
  rw [start_succ]
  unfold movedEnd movedStart
  nlinarith [sq_nonneg (n : ℝ)]

private theorem start_pos (n : ℕ) : 0 < start n := by
  unfold start
  positivity

private theorem start_le_end (n : ℕ) : start n ≤ blockEnd n := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold blockEnd
  linarith

private theorem moved_start_le_end (n : ℕ) : movedStart n ≤ movedEnd n := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold movedEnd
  linarith

private theorem end_lt_moved_start (n : ℕ) : blockEnd n < movedStart n := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  linarith [gap_left n]

private theorem moved_end_lt_next_start (n : ℕ) : movedEnd n < start (n + 1) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  linarith [gap_right n]

private theorem end_mono : Monotone blockEnd := by
  apply (strictMono_nat_of_lt_succ ?_).monotone
  intro n
  exact (end_lt_moved_start n).trans_le
    ((moved_start_le_end n).trans
      ((moved_end_lt_next_start n).le.trans (start_le_end (n + 1))))

private theorem moved_start_mono : Monotone movedStart := by
  apply (strictMono_nat_of_lt_succ ?_).monotone
  intro n
  exact (moved_start_le_end n).trans_lt
    ((moved_end_lt_next_start n).trans_le
      ((start_le_end (n + 1)).trans (end_lt_moved_start (n + 1)).le))

private theorem moved_end_mono : Monotone movedEnd := by
  apply (strictMono_nat_of_lt_succ ?_).monotone
  intro n
  exact (moved_end_lt_next_start n).trans_le
    ((start_le_end (n + 1)).trans
      ((end_lt_moved_start (n + 1)).le.trans (moved_start_le_end (n + 1))))

private theorem start_mono : Monotone start := by
  apply (strictMono_nat_of_lt_succ ?_).monotone
  intro n
  rw [start_succ]
  linarith [start_pos n]

theorem sparse_color_separation : SeparationStatement := by
  rintro ⟨a, b, hab⟩
  let gap := |a - b| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt gap
  let upper := max (blockEnd N) (movedEnd N + gap)
  obtain ⟨u, hu, v, hv, hlarge, hclose⟩ := hab (upper + |a|)
  obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion.mp hv
  have hu_pos : 0 ≤ u := (start_pos i).le.trans hi
  have hu_large : upper < u := by
    have htri := abs_sub u a
    rw [abs_of_nonneg hu_pos] at htri
    linarith
  have huv : |u-v| < gap := by
    have hid : u - v = (u - a - (v - b)) + (a - b) := by ring
    conv_lhs => rw [hid]
    exact (abs_add_le _ _).trans_lt (by dsimp [gap]; linarith)
  have hNi : N < i := by
    by_contra! h
    exact (not_lt_of_ge (hi'.trans ((end_mono h).trans (le_max_left _ _)))) hu_large
  have hNj : N < j := by
    by_contra! h
    have hupper : movedEnd N + gap ≤ upper := le_max_right _ _
    have hvle := hj'.trans (moved_end_mono h)
    have hh := le_abs_self (u-v)
    linarith
  rcases le_total i j with hij | hji
  · have hval := moved_start_mono hij
    have hcast : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hNi.le
    have hh := neg_le_abs (u-v)
    linarith [gap_left i]
  · rcases hji.eq_or_lt with heq | hlt
    · subst j
      have hcast : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hNi.le
      have hh := neg_le_abs (u-v)
      linarith [gap_left i]
    · have hval := start_mono (Nat.succ_le_of_lt hlt)
      have hcast : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hNj.le
      have hh := le_abs_self (u-v)
      linarith [gap_right j]

#print axioms sparse_color_separation

end TopologyChallenge
