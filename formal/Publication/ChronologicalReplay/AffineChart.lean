module

public import Publication.ChronologicalReplay.LinearRows
public import Publication.ChronologicalReplay.Geometry
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open scoped BigOperators
open Finset
namespace ChronologicalReplay.Order

theorem initial0 (a : ℝ) : initialPoint a 0 = north := by simp [initialPoint]
theorem initial1 (a : ℝ) : initialPoint a 1 = south := by simp [initialPoint]
theorem initial2 (a : ℝ) : initialPoint a 2 = (a, 0) := by simp [initialPoint]

noncomputable def meanPoint {I : Type*} [Fintype I] (w : I → ℝ) (p : I → Point) : Point :=
  (∑ i, w i * (p i).1, ∑ i, w i * (p i).2)

private noncomputable def readX (j : Readout) : ℝ :=
  if j.val = 0 then 1/4 else if j.val = 1 then -1/4 else 0
private noncomputable def readY (j : Readout) : ℝ :=
  if j.val = 2 then 1/4 else if j.val = 3 then -1/4 else 0

private theorem read_affine (p : Point) (j : Readout) :
    read p j = 1/4 + p.1 * readX j + p.2 * readY j := by
  fin_cases j <;> simp [read, readX, readY] <;> ring

theorem mix_read {I : Type*} [Fintype I] (w : I → ℝ) (p : I → Point) (hw : ∑ i, w i = 1) (j : Readout) :
    (∑ i, w i * read (p i) j) = read (meanPoint w p) j := by
  simp only [read_affine, meanPoint]
  exact ChronologicalReplay.LinearRows.mix_affine w (fun i => (p i).1) (fun i => (p i).2) (1/4) _ _ hw

theorem read_total (p : Point) : ∑ j, read p j = 1 := by
  rw [Fin.sum_univ_four]
  simp [read]
  ring

theorem read_injective : Function.Injective read := by
  intro p q eq
  have hx := congrFun eq (0 : Readout)
  have hy := congrFun eq (2 : Readout)
  simp [read] at hx hy
  exact Prod.ext (by linarith) (by linarith)

theorem square_of_read (p : Point) (h : ∀ j, 0 ≤ read p j) : inSquare p := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [read] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem total_mixture {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ) (r : I → J → ℝ)
    (h : ∀ i, ∑ j, r i j = 1) : (∑ j, ∑ i, w i * r i j) = ∑ i, w i := by
  rw [sum_comm]
  simp_rw [← mul_sum, h, mul_one]

/-- When exact mixture generates three independent native rows from three
hidden rows, every normalized hidden row is in the same affine chart. -/
theorem recover_chart {J : Type*} [Fintype J] (chart : Point → J → ℝ)
    (total : ∀ p, ∑ j, chart p j = 1)
    (transport : ∀ (w : Fin 3 → ℝ) (p : Fin 3 → Point), (∑ i, w i = 1) → ∀ j,
      (∑ i, w i * chart (p i) j) = chart (meanPoint w p) j)
    (p : Fin 3 → Point) (hidden : Fin 3 → J → ℝ) (w : Fin 3 → Fin 3 → ℝ)
    (independent : LinearIndependent ℝ (fun i => chart (p i)))
    (hiddenTotal : ∀ k, ∑ j, hidden k j = 1)
    (mix : ∀ i j, ∑ k, w i k * hidden k j = chart (p i) j) :
    ∃ h : Fin 3 → Point, ∀ k, hidden k = chart (h k) := by
  classical
  have rows : ∀ i, ∃ c : Fin 3 → ℝ, (∑ k, c k • hidden k) = chart (p i) := by
    intro i
    refine ⟨w i, ?_⟩
    funext j
    simpa using mix i j
  choose coefficients hcoeff using
    ChronologicalReplay.LinearRows.hidden_in_observed_span _ hidden independent rows rfl
  refine ⟨fun k => meanPoint (coefficients k) p, ?_⟩
  intro k
  have e (j) : (∑ i, coefficients k i * chart (p i) j) = hidden k j := by
    simpa using congrFun (hcoeff k) j
  have hmass := ChronologicalReplay.LinearRows.normalized_coefficients (coefficients k) (fun i => chart (p i))
    (hidden k) (fun i => total (p i)) (hiddenTotal k) e
  funext j
  exact (e j).symm.trans (transport _ _ hmass j)

end ChronologicalReplay.Order
