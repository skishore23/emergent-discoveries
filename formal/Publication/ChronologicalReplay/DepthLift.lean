module

public import Publication.ChronologicalReplaySpec
public import Publication.ChronologicalReplay.Geometry
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
namespace ChronologicalReplay.Depth

private noncomputable def readKernel {m : ℕ} (points : Fin m → Point)
    (square : ∀ s, inSquare (points s)) : LastKernel m where
  emit := fun s => read (points s)
  nonneg := fun s => (normalized_read _ (square s)).1
  total := fun s => (normalized_read _ (square s)).2

private noncomputable def halfKernel {m : ℕ} (perm : Bool → Fin m → Fin m) : MarkKernel m where
  joint := fun s b t => if t = perm b s then 1/2 else 0
  nonneg := by intro s b t; split <;> norm_num
  total := by intro s; simp

private theorem half_likelihood {m n : ℕ} (perm : Bool → Fin m → Fin m)
    (tail : Tail m n) (s : Fin m) (b : Bool) (bits : Bits n) (j : Order.Readout) :
    (Tail.step (halfKernel perm) tail).likelihood s (.cons b bits) j =
      tail.likelihood (perm b s) bits j/2 := by
  simp [Tail.likelihood,halfKernel,ite_mul,div_eq_mul_inv,mul_comm]

private theorem input_square (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) (s : Fin 3) :
    inSquare (Order.initialPoint a s) := by
  fin_cases s
  · norm_num [Order.initialPoint,inSquare,north]
  · norm_num [Order.initialPoint,inSquare,south]
  · norm_num [Order.initialPoint,inSquare]
    constructor <;> linarith

private def hIndex (c : Bool) (i : Fin 3) : Fin 3 :=
  if c then (if i = 0 then 1 else if i = 1 then 0 else 2) else i

private theorem input_hIndex (a : ℝ) (b : Bool) (i : Fin 3) :
    Order.initialPoint a (hIndex b i) = applyMark .H b (Order.initialPoint a i) := by
  fin_cases i <;> cases b <;> norm_num [Order.initialPoint,hIndex,applyMark,Order.H,north,south]

private def bottomVertex (i : Fin 3) : Point :=
  if i = 0 then north else if i = 1 then (-1,-1) else (1,-1)

private noncomputable def bottomWeight (p : Point) (i : Fin 3) : ℝ :=
  if i = 0 then (1+p.2)/2 else
  if i = 1 then (1-p.2-2*p.1)/4 else (1-p.2+2*p.1)/4

private theorem bottom_square (s : Fin 3) : inSquare (bottomVertex s) := by
  fin_cases s <;> norm_num [bottomVertex,inSquare,north]

private theorem bottom_read (p : Point) (j : Order.Readout) :
    (∑ u : Fin 3, (bottomWeight p u/2)*read (bottomVertex u) j) = read p j/2 := by
  fin_cases j <;> norm_num [Fin.sum_univ_three,bottomWeight,bottomVertex,read,north] <;> ring

/-- The last marked step may be either of the two maps. -/
private noncomputable def finalStep (op : Map) (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) :
    MarkKernel 3 where
  joint := fun s b t => bottomWeight (applyMark op b (Order.initialPoint a s)) t/2
  nonneg := by
    intro s b t
    cases op <;> fin_cases s <;> cases b <;> fin_cases t <;>
      norm_num [bottomWeight,applyMark,Order.initialPoint,Order.A,Order.H,north,south] <;> linarith
  total := by
    intro s
    rw [Fintype.sum_bool]
    norm_num [Fin.sum_univ_three,bottomWeight]
    ring

/-- Capacity three keeps the original point labels until the last step. -/
private noncomputable def threeTail (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) :
    {n : ℕ} → (ops : Schedule n) → NoEarlyA ops → Tail 3 n
  | _, .nil, _ => .last (readKernel (Order.initialPoint a) (input_square a ha hb))
  | _, .cons op .nil, _ => .step (finalStep op a ha hb) (.last (readKernel bottomVertex bottom_square))
  | _, .cons _ (.cons op rest), allowed =>
      .step (halfKernel hIndex) (threeTail a ha hb (.cons op rest) allowed.2)

private theorem three_tail_likelihood (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) :
    ∀ (n : ℕ) (ops : Schedule n) (allowed : NoEarlyA ops)
      (s : Fin 3) (bits : Bits n) (j : Order.Readout),
      (threeTail a ha hb ops allowed).likelihood s bits j =
        read (evolve ops bits (Order.initialPoint a s)) j / (2 : ℝ)^n := by
  intro n
  induction n with
  | zero =>
    intro ops allowed s bits j
    cases ops
    cases bits
    simp [threeTail,Tail.likelihood,readKernel,evolve]
  | succ n ih =>
    intro ops allowed s bits j
    cases ops with
    | cons op rest =>
      cases bits with
      | cons b bits =>
        cases rest with
        | nil =>
          cases bits
          change (∑ t : Fin 3, (bottomWeight (applyMark op b (Order.initialPoint a s)) t/2) *
            read (bottomVertex t) j) = read (applyMark op b (Order.initialPoint a s)) j/(2 : ℝ)^1
          rw [bottom_read,pow_one]
        | cons next remaining =>
          have hop : op = .H := allowed.1 (Nat.succ_pos _)
          subst op
          rw [threeTail,half_likelihood,ih]
          rw [evolve, input_hIndex, pow_succ]
          ring

private noncomputable def uniformFirst : FirstKernel 3 where
  mass := fun _ => 1/3
  emit := fun s i => if s = i then 1 else 0
  mass_nonneg := by intro s; norm_num
  emit_nonneg := by intro s i; split <;> norm_num
  mass_total := by norm_num [Fin.sum_univ_three]
  emit_total := by intro s; simp

theorem no_early_A_width_three {n : ℕ} (ops : Schedule n) (a : ℝ)
    (ha : 0 < a) (hb : a ≤ 1/2) (allowed : NoEarlyA ops) : Realizes ops a 3 := by
  refine ⟨⟨uniformFirst,threeTail a ha hb ops allowed⟩, ?_⟩
  intro i bits j
  change (∑ s : Fin 3, (1/3 : ℝ)*(if s = i then 1 else 0)*
    (threeTail a ha hb ops allowed).likelihood s bits j) = _
  rw [Finset.sum_eq_single i]
  · simp only [eq_self,ite_true,mul_one]
    rw [three_tail_likelihood]
    unfold nativeJoint
    ring
  · intro s _ hs
    simp [hs]
  · simp

#print axioms three_tail_likelihood
#print axioms no_early_A_width_three
private def corner (s : Fin 4) : Point :=
  (if s.val < 2 then -1 else 1, if s = 0 ∨ s = 2 then -1 else 1)

private theorem corner_square (s : Fin 4) : inSquare (corner s) := by
  fin_cases s <;> norm_num [corner,inSquare]

private def cornerIndex (op : Map) (b : Bool) (s : Fin 4) : Fin 4 :=
  if b then
    match op with
    | .H => if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2
    | .A => if s = 0 then 3 else if s = 1 then 2 else if s = 2 then 1 else 0
  else s

private theorem corner_after (op : Map) (b : Bool) (s : Fin 4) :
    corner (cornerIndex op b s) = applyMark op b (corner s) := by
  cases op <;> cases b <;> fin_cases s <;> norm_num [corner,cornerIndex,applyMark,Order.H,Order.A]

private noncomputable def fourTail : {n : ℕ} → Schedule n → Tail 4 n
  | _, .nil => .last (readKernel corner corner_square)
  | _, .cons op rest => .step (halfKernel (cornerIndex op)) (fourTail rest)

private theorem four_tail_likelihood :
    ∀ (n : ℕ) (ops : Schedule n) (s : Fin 4) (bits : Bits n) (j : Order.Readout),
      (fourTail ops).likelihood s bits j = read (evolve ops bits (corner s)) j/(2 : ℝ)^n := by
  intro n
  induction n with
  | zero =>
    intro ops s bits j
    cases ops
    cases bits
    simp [fourTail,Tail.likelihood,readKernel,evolve]
  | succ n ih =>
    intro ops s bits j
    cases ops with
    | cons op rest =>
      cases bits with
      | cons b bits =>
        rw [fourTail,half_likelihood,ih,corner_after,evolve,pow_succ]
        ring

private noncomputable def cornerWeight (p : Point) (s : Fin 4) : ℝ :=
  (1+(corner s).1*p.1)*(1+(corner s).2*p.2)/4

private noncomputable def cornerMass (a : ℝ) (s : Fin 4) : ℝ :=
  (3+(corner s).1*a)/12

private theorem cornerMass_average (a : ℝ) (s : Fin 4) :
    (∑ i : Order.Input, cornerWeight (Order.initialPoint a i) s) = 3*cornerMass a s := by
  fin_cases s <;>
    norm_num [Fin.sum_univ_three,cornerWeight,cornerMass,corner,Order.initialPoint,north,south] <;> ring

private theorem cornerMass_pos (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) (s : Fin 4) :
    0 < cornerMass a s := by
  fin_cases s <;> norm_num [cornerMass,corner] <;> linarith

private theorem inputCorner_nonneg (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2)
    (i : Order.Input) (s : Fin 4) : 0 ≤ cornerWeight (Order.initialPoint a i) s := by
  fin_cases i <;> fin_cases s <;>
    norm_num [cornerWeight,corner,Order.initialPoint,north,south] <;> linarith

private noncomputable def cornerFirst (a : ℝ) (ha : 0 < a) (hb : a ≤ 1/2) :
    FirstKernel 4 where
  mass := cornerMass a
  emit := fun s i => cornerWeight (Order.initialPoint a i) s/(3*cornerMass a s)
  mass_nonneg := fun s => (cornerMass_pos a ha hb s).le
  emit_nonneg := fun s i => div_nonneg (inputCorner_nonneg a ha hb i s)
    (mul_nonneg (by norm_num) (cornerMass_pos a ha hb s).le)
  mass_total := by norm_num [Fin.sum_univ_four,cornerMass,corner]; ring
  emit_total := by
    intro s
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [cornerMass_average]
    exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) (cornerMass_pos a ha hb s).ne')

private noncomputable def signs : {n : ℕ} → Schedule n → Bits n → Point
  | _, .nil, .nil => (1,1)
  | _, .cons op ops, .cons b bits => applyMark op b (signs ops bits)

private theorem evolve_signs :
    ∀ (n : ℕ) (ops : Schedule n) (bits : Bits n) (p : Point),
      evolve ops bits p = ((signs ops bits).1*p.1,(signs ops bits).2*p.2) := by
  intro n ops
  induction ops with
  | nil =>
    intro bits p
    cases bits
    simp [evolve,signs]
  | cons op rest ih =>
    intro bits p
    cases bits with
    | cons b bits =>
      rw [evolve,ih]
      cases op <;> cases b <;> simp [signs,applyMark,Order.H,Order.A]

private theorem corner_signed_read (p z : Point) (j : Order.Readout) :
    (∑ s : Fin 4, cornerWeight p s * read (z.1*(corner s).1,z.2*(corner s).2) j) =
      read (z.1*p.1,z.2*p.2) j := by
  fin_cases j <;> norm_num [Fin.sum_univ_four,cornerWeight,corner,read] <;> ring

theorem every_schedule_width_four {n : ℕ} (ops : Schedule n) (a : ℝ)
    (ha : 0 < a) (hb : a ≤ 1/2) : Realizes ops a 4 := by
  refine ⟨⟨cornerFirst a ha hb,fourTail ops⟩, ?_⟩
  intro i bits j
  let p := Order.initialPoint a i
  change (∑ s : Fin 4, cornerMass a s*(cornerWeight p s/(3*cornerMass a s))*
    (fourTail ops).likelihood s bits j) = _
  have cell (s : Fin 4) : cornerMass a s*(cornerWeight p s/(3*cornerMass a s))*
      (fourTail ops).likelihood s bits j =
      (cornerWeight p s*read (evolve ops bits (corner s)) j)/(3*(2 : ℝ)^n) := by
    rw [four_tail_likelihood]
    field_simp [(cornerMass_pos a ha hb s).ne']
  simp_rw [cell, div_eq_mul_inv, ← Finset.sum_mul, evolve_signs]
  rw [corner_signed_read]
  unfold nativeJoint
  rw [div_eq_mul_inv,evolve_signs]

#print axioms four_tail_likelihood
#print axioms every_schedule_width_four

end ChronologicalReplay.Depth
