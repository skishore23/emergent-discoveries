import PentagonAlignmentSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace SpectralAccumulation.PentagonAlignment

open scoped BigOperators

private theorem adjacentLetters (a x y : Letter) (hx : inEdge x a) (hy : inEdge y a) :
    ¬ (y = x + 2 ∨ x = y + 2) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y <;>
    fin_cases a <;> decide

/-- Otherwise a full five-cycle would have strictly increasing residuals around the circle. -/
theorem orderedPreservationForcesMissing (D : Finset (Word n)) (score : Word n → Fin n → ℝ)
    (preserved : preserves D score) : missingLetter D := by
  classical
  intro i a
  by_contra! none
  choose w mem fits label using none
  have increases (b : Letter) : score (w b) i < score (w (b + 2)) i := by
    have separated : ∃ j, w (b + 2) j = w b j + 2 ∨ w b j = w (b + 2) j + 2 :=
      ⟨i, Or.inl (by rw [label, label])⟩
    obtain ⟨j, good⟩ := preserved _ (mem b) _ (mem (b + 2)) separated
    have same : j = i := by
      by_contra other
      have notSeparated := adjacentLetters (a j) _ _ (fits b j other) (fits (b + 2) j other)
      exact notSeparated (good.imp And.left And.left)
    subst j
    rcases good with forward | backward
    · exact forward.2
    · have impossible := backward.1
      rw [label, label] at impossible
      fin_cases b <;> contradiction
  have cycle := (increases 0).trans ((increases 2).trans ((increases 4).trans
    ((increases 1).trans (increases 3))))
  exact (lt_irrefl (score (w 0) i)) cycle

private abbrev Other (i : Fin n) := {j : Fin n // j ≠ i} → Letter

private def split (i : Fin n) : Word n ≃ Letter × Other i where
  toFun y := (y i, fun j => y j)
  invFun az j := if h : j = i then az.1 else az.2 ⟨j, h⟩
  left_inv y := by
    funext j
    by_cases eq : j = i
    · subst j; simp
    · simp [eq]
  right_inv az := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

private theorem joinHere (i : Fin n) (a : Letter) (z : Other i) : ((split i).symm (a, z)) i = a := by
  simp [split]

private theorem joinAway (i : Fin n) (a : Letter) (z : Other i) (j : Fin n) (ne : j ≠ i) :
    ((split i).symm (a, z)) j = z ⟨j, ne⟩ := by simp [split, ne]

private noncomputable def fiber (D : Finset (Word n)) (i : Fin n) (z : Other i) : Finset Letter := by
  classical
  exact Finset.univ.filter (fun a => (split i).symm (a, z) ∈ D)

private theorem mem_fiber (D : Finset (Word n)) (i : Fin n) (z : Other i) (a : Letter) :
    a ∈ fiber D i z ↔ (split i).symm (a, z) ∈ D := by simp [fiber]

private theorem card_fibers (D : Finset (Word n)) (i : Fin n) :
    D.card = ∑ z : Other i, (fiber D i z).card := by
  classical
  rw [Finset.card_eq_sum_ones D]
  have sumIndicator : (∑ y : Word n, if y ∈ D then (1 : ℕ) else 0) = ∑ _y ∈ D, (1 : ℕ) := by
    rw [← Finset.sum_filter]
    simp
  rw [← sumIndicator, ← Equiv.sum_comp (split i).symm (fun y => if y ∈ D then (1 : ℕ) else 0),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.card_eq_sum_ones, fiber, Finset.sum_filter]

/-- Processed coordinates carry edge labels, and unprocessed coordinates retain their vertices. -/
private noncomputable def expanded (D : Finset (Word n)) (s : Finset (Fin n)) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun y => ∃ x ∈ D,
    (∀ j ∈ s, inEdge (x j) (y j)) ∧ (∀ j ∉ s, x j = y j)

private theorem mem_expanded (D : Finset (Word n)) (s : Finset (Fin n)) (y : Word n) :
    y ∈ expanded D s ↔ ∃ x ∈ D, (∀ j ∈ s, inEdge (x j) (y j)) ∧ (∀ j ∉ s, x j = y j) := by
  simp [expanded]

private theorem expand_empty (D : Finset (Word n)) : expanded D ∅ = D := by
  ext y
  rw [mem_expanded]
  constructor
  · rintro ⟨x, hx, _, eq⟩
    have same : x = y := funext fun j => eq j (Finset.notMem_empty j)
    exact same ▸ hx
  · exact fun hy => ⟨y, hy, fun j hj => (Finset.notMem_empty j hj).elim, fun _ _ => rfl⟩

private def edgeLabels (s : Finset Letter) : Finset Letter := s ∪ s.image (· - 1)

private theorem edgeExpansion (s : Finset Letter) (small : s.card ≤ 4) :
    5 * s.card ≤ 4 * (edgeLabels s).card := by
  have all : ∀ s : Finset Letter, s.card ≤ 4 → 5 * s.card ≤ 4 * (edgeLabels s).card := by decide
  exact all s small

private theorem fibers_are_proper (D : Finset (Word n)) (h : missingLetter D) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∉ s) (z : Other i) : (fiber (expanded D s) i z).card ≤ 4 := by
  classical
  let y := (split i).symm (0, z)
  obtain ⟨b, absent⟩ := h i y
  have noB : b ∉ fiber (expanded D s) i z := by
    intro present
    obtain ⟨x, hx, edges, fixed⟩ :=
      (mem_expanded D s _).mp ((mem_fiber _ i z b).mp present)
    refine absent x hx ?_ ((fixed i hi).trans (joinHere i b z))
    · intro j ne
      by_cases hj : j ∈ s
      · have edge := edges j hj
        rw [joinAway i b z j ne] at edge
        simpa [y, joinAway i 0 z j ne] using edge
      · have eq := fixed j hj
        rw [joinAway i b z j ne] at eq
        exact Or.inl (eq.trans (joinAway i 0 z j ne).symm)
  have strict : (fiber (expanded D s) i z).card < (Finset.univ : Finset Letter).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun eq => noB (eq ▸ Finset.mem_univ b)⟩
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff] using strict

private theorem fiberExpands (D : Finset (Word n)) (s : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ s) (z : Other i) :
    edgeLabels (fiber (expanded D s) i z) ⊆ fiber (expanded D (insert i s)) i z := by
  intro a ha
  obtain ⟨b, hb, edgeAt⟩ : ∃ b ∈ fiber (expanded D s) i z, inEdge b a := by
    rcases Finset.mem_union.mp ha with old | shifted
    · exact ⟨a, old, Or.inl rfl⟩
    · obtain ⟨b, present, rfl⟩ := Finset.mem_image.mp shifted
      refine ⟨b, present, Or.inr ?_⟩
      fin_cases b <;> decide
  obtain ⟨x, hx, edges, fixed⟩ := (mem_expanded D s _).mp ((mem_fiber _ i z b).mp hb)
  apply (mem_fiber _ i z a).mpr
  refine (mem_expanded D (insert i s) _).mpr ⟨x, hx, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have eq := (fixed j hi).trans (joinHere j b z)
      simpa only [joinHere, eq] using edgeAt
    · have ne : j ≠ i := fun equal => hi (equal ▸ hj)
      rw [joinAway i a z j ne]
      simpa only [joinAway i b z j ne] using edges j hj
  · intro j hj
    have ne : j ≠ i := fun equal => hj (Finset.mem_insert.mpr (Or.inl equal))
    have no : j ∉ s := fun hjs => hj (Finset.mem_insert.mpr (Or.inr hjs))
    rw [joinAway i a z j ne]
    simpa only [joinAway i b z j ne] using fixed j no

private theorem stepExpansion (D : Finset (Word n)) (h : missingLetter D) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∉ s) : 5 * (expanded D s).card ≤ 4 * (expanded D (insert i s)).card := by
  rw [card_fibers (expanded D s) i, card_fibers (expanded D (insert i s)) i,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  exact (edgeExpansion _ (fibers_are_proper D h s i hi z)).trans
    (Nat.mul_le_mul_left 4 (Finset.card_le_card (fiberExpands D s i hi z)))

/-- Each processed coordinate expands cardinality by at least five quarters. -/
theorem missingLetterBound (D : Finset (Word n)) (h : missingLetter D) : D.card ≤ 4 ^ n := by
  have iterated (s : Finset (Fin n)) : 5 ^ s.card * D.card ≤ 4 ^ s.card * (expanded D s).card := by
    induction s using Finset.induction_on with
    | empty => simp [expand_empty]
    | @insert i s fresh previous =>
      rw [Finset.card_insert_of_notMem fresh, pow_succ, pow_succ]
      calc _ = 5 * (5 ^ s.card * D.card) := by ac_rfl
        _ ≤ 5 * (4 ^ s.card * (expanded D s).card) := Nat.mul_le_mul_left 5 previous
        _ = 4 ^ s.card * (5 * (expanded D s).card) := by ac_rfl
        _ ≤ 4 ^ s.card * (4 * (expanded D (insert i s)).card) :=
          Nat.mul_le_mul_left _ (stepExpansion D h s i fresh)
        _ = _ := by rw [Nat.mul_assoc]
  have bound : (expanded D Finset.univ).card ≤ 5 ^ n := by
    simpa using Finset.card_le_univ (expanded D (Finset.univ : Finset (Fin n)))
  have full : 5 ^ n * D.card ≤ 4 ^ n * 5 ^ n := by
    simpa using (iterated (Finset.univ : Finset (Fin n))).trans (Nat.mul_le_mul_left _ bound)
  rw [Nat.mul_comm (4 ^ n)] at full
  exact Nat.le_of_mul_le_mul_left full (Nat.pow_pos (by decide))

/-- At most four letters per coordinate in the exponential rate, even with arbitrary joint offsets. -/
theorem alignedPentagonBound : exponentialBound := by
  intro n D score preserved
  exact missingLetterBound D (orderedPreservationForcesMissing D score preserved)

private def rank (a : Letter) : ℕ :=
  match a.val with
  | 4 => 1
  | 1 => 2
  | 3 => 3
  | _ => 0

private theorem rankIncreases (x y : Letter) (hx : x ≠ 0) (hy : y ≠ 0)
    (step : y = x + 2) : rank x < rank y := by
  fin_cases x <;> fin_cases y <;> first | contradiction | decide

/-- The product deletion realizes the bound using residuals in the half-open unit interval. -/
theorem alignedPentagonAttainsWithUnitScores (n : ℕ) :
    ∃ (D : Finset (Word n)) (score : Word n → Fin n → ℝ),
      preserves D score ∧ D.card = 4 ^ n ∧ ∀ x i, 0 ≤ score x i ∧ score x i < 1 := by
  let letters : Finset Letter := Finset.univ.erase 0
  let D := Fintype.piFinset (fun _ : Fin n => letters)
  refine ⟨D, fun w i => (rank (w i) : ℝ) / 4, ?_, ?_, ?_⟩
  · rintro x hx y hy ⟨i, distinct⟩
    have hx0 := (Finset.mem_erase.mp ((Fintype.mem_piFinset.mp hx) i)).1
    have hy0 := (Finset.mem_erase.mp ((Fintype.mem_piFinset.mp hy) i)).1
    rcases distinct with forward | backward
    · refine ⟨i, Or.inl ⟨forward, ?_⟩⟩
      apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 4)
      exact_mod_cast rankIncreases _ _ hx0 hy0 forward
    · refine ⟨i, Or.inr ⟨backward, ?_⟩⟩
      apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 4)
      exact_mod_cast rankIncreases _ _ hy0 hx0 backward
  · simp [D, letters, Finset.card_erase_of_mem]
  · intro x i
    have small (a : Letter) : rank a < 4 := by fin_cases a <;> decide
    have less : (rank (x i) : ℝ) < 4 := by exact_mod_cast small (x i)
    have nonneg : 0 ≤ (rank (x i) : ℝ) := Nat.cast_nonneg _
    constructor <;> dsimp <;> linarith

/-- The product deletion realizes the bound in every block length. -/
theorem alignedPentagonAttains : attainedBound := by
  intro n
  obtain ⟨D, score, preserves, card, _⟩ := alignedPentagonAttainsWithUnitScores n
  exact ⟨D, score, preserves, card⟩

end SpectralAccumulation.PentagonAlignment

#print axioms SpectralAccumulation.PentagonAlignment.orderedPreservationForcesMissing
#print SpectralAccumulation.PentagonAlignment.preserves
#print SpectralAccumulation.PentagonAlignment.orderedDistinction
#print SpectralAccumulation.PentagonAlignment.exponentialBound
#print SpectralAccumulation.PentagonAlignment.attainedBound
#check SpectralAccumulation.PentagonAlignment.alignedPentagonBound
#print axioms SpectralAccumulation.PentagonAlignment.alignedPentagonBound
#check SpectralAccumulation.PentagonAlignment.alignedPentagonAttains
#print axioms SpectralAccumulation.PentagonAlignment.alignedPentagonAttains
