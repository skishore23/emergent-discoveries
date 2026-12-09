import TraceShiftCount

namespace TraceShiftRelay

variable {K : Type*} [Field K] {p : ℕ} {c : K} {r k : ℕ}

def GridConstant (g : Fin (r + 1) → Fin (k + 1) → K) : Prop :=
  ∀ i j, g i j = g i 0

theorem gridConstant_iff (hn : ∀ t : K, slope p c t ≠ 0)
    (x : Fin (r + 1) → K) (y : Fin (k + 1) → K) :
    GridConstant (output (localTable p c) (x, y)) ↔ Constant y := by
  constructor
  · intro h j
    have he := h 0 j
    change slope p c (x 0) * y j + x 0 = slope p c (x 0) * y 0 + x 0 at he
    exact mul_left_cancel₀ (hn _) (add_right_cancel he)
  · intro h i j
    change slope p c (x i) * y j + x i = slope p c (x i) * y 0 + x i
    rw [h j]

variable [Fintype K] [DecidableEq K] [Fact p.Prime] [CharP K p]

theorem image_count_succ (hn : ∀ t : K, slope p c t ≠ 0) :
    (Finset.univ.image (output (r := r + 1) (k := k + 1) (localTable p c))).card =
      Fintype.card K ^ (r + 1) +
      (Fintype.card K ^ (r + 1) - (Fintype.card K - 1) * p ^ r) *
      (Fintype.card K ^ (k + 1) - Fintype.card K) := by
  classical
  let image := Finset.univ.image (output (r := r + 1) (k := k + 1) (localTable p c))
  let S := (Fin (r + 1) → K) ⊕
    ({ x : Fin (r + 1) → K // Canonical p c x } ×
      { y : Fin (k + 1) → K // ¬ Constant y })
  -- The left summand gives repeated columns. The right summand gives the
  -- nonconstant column tuples of every canonical row vector.
  let encode : S → ↥image := fun s =>
    match s with
    | .inl x => ⟨output (localTable p c) (x, fun _ => 0),
          Finset.mem_image.mpr ⟨(x, fun _ => 0), Finset.mem_univ _, rfl⟩⟩
    | .inr xy => ⟨output (localTable p c) (xy.1.1, xy.2.1),
          Finset.mem_image.mpr ⟨(xy.1.1, xy.2.1), Finset.mem_univ _, rfl⟩⟩
  have hsep (x : Fin (r + 1) → K)
      (xy : { x : Fin (r + 1) → K // Canonical p c x } ×
        { y : Fin (k + 1) → K // ¬ Constant y }) :
      encode (.inl x) ≠ encode (.inr xy) := by
    intro he
    have hg := (gridConstant_iff (k := k) hn x (fun _ => 0)).mpr (fun _ => rfl)
    have he' := congrArg Subtype.val he
    change output (localTable p c) (x, fun _ => 0) =
      output (localTable p c) (xy.1.1, xy.2.1) at he'
    rw [he'] at hg
    exact xy.2.2 ((gridConstant_iff hn _ _).mp hg)
  have hi : Function.Injective encode := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl z =>
        congr 1
        funext i
        have he := congrFun (congrFun (congrArg Subtype.val h) i) 0
        simpa [encode, output, localTable] using he
      | inr zv => exact (hsep x zv h).elim
    | inr xy =>
      cases b with
      | inl z => exact (hsep z xy h.symm).elim
      | inr zv =>
        obtain ⟨hx, hy⟩ := canonical_unique hn xy.1.2 zv.1.2 xy.2.2
          (congrArg Subtype.val h)
        exact congrArg Sum.inr (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
  have hs : Function.Surjective encode := by
    intro g
    obtain ⟨⟨x, y⟩, _, hg⟩ := Finset.mem_image.mp g.2
    by_cases hy : Constant y
    · refine ⟨.inl (fun i => g.1 i 0), Subtype.ext (funext fun i => funext fun j => ?_)⟩
      have hc := (gridConstant_iff hn x y).mpr hy
      rw [hg] at hc
      simpa [encode, output, localTable] using (hc i j).symm
    · obtain ⟨z, v, hz, he⟩ := normalize hn x y
      have hv : ¬ Constant v := by
        intro h
        have hc := (gridConstant_iff hn z v).mpr h
        rw [he] at hc
        exact hy ((gridConstant_iff hn x y).mp hc)
      exact ⟨.inr (⟨z, hz⟩, ⟨v, hv⟩), Subtype.ext (he.trans hg)⟩
  change image.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective encode ⟨hi, hs⟩)]
  dsimp [S]
  rw [Fintype.card_sum, Fintype.card_prod, canonical_card, nonconstant_card]
  simp

theorem statement_proof : statement := by
  intro K _ _ _ p r k _ _ c hr hk hn
  cases r with
  | zero => omega
  | succ r =>
    cases k with
    | zero => omega
    | succ k => simpa using (image_count_succ (r := r) (k := k) hn)

#print axioms statement_proof

end TraceShiftRelay
