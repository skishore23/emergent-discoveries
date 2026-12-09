import SparseInverseHubs

namespace SparseInverse

structure LocalRules (n m : ℕ) where
  support : Fin n → Finset (Fin m)
  rule : (i : Fin n) → (↑(support i) → ZMod 5) → ZMod 5

namespace LocalRules

variable {n m : ℕ}

def eval (A : LocalRules n m) (i : Fin n) (w : Word m) : ZMod 5 :=
  A.rule i (fun j => w j.val)

def Decodes (A : LocalRules n m) {D : Finset (Word n)} (b : Domain D → Word m) : Prop :=
  ∀ x i, A.eval i (b x) = x.val i

def Good (A : LocalRules n m) (i : Fin n) : Prop :=
  ∀ x y : ↑(A.support i) → ZMod 5, (∀ j, Near (x j) (y j)) → Near (A.rule i x) (A.rule i y)

def Bad (A : LocalRules n m) (i : Fin n) : Prop := ¬ A.Good i

theorem bad_iff_witness (A : LocalRules n m) (i : Fin n) :
    A.Bad i ↔ ∃ x y : ↑(A.support i) → ZMod 5,
      (∀ j, Near (x j) (y j)) ∧ 2 ≤ cyclicDistance (A.rule i y - A.rule i x) := by
  classical
  unfold Bad Good
  push Not
  simp only [near_iff_distance, not_le, Nat.succ_le_iff]

theorem good_iff_eval (A : LocalRules n m) (i : Fin n) :
    A.Good i ↔ ScalarPreserves (A.eval i) := by
  classical
  constructor
  · intro h x y hxy
    exact h _ _ (fun j => hxy j.val)
  · intro h x y hxy
    let extend (v : ↑(A.support i) → ZMod 5) (j : Fin m) :=
      if hj : j ∈ A.support i then v ⟨j, hj⟩ else 0
    have hn : Coarse (extend x) (extend y) := by
      intro j
      by_cases hj : j ∈ A.support i
      · simpa only [extend, dite_eq_left hj] using hxy ⟨j, hj⟩
      · simpa only [extend, dite_eq_right hj] using near_refl 0
    have he (v : ↑(A.support i) → ZMod 5) : A.eval i (extend v) = A.rule i v := by
      unfold eval
      congr 1
      funext j
      simp [extend, j.property]
    simpa only [he] using h _ _ hn

theorem projection_in_support (A : LocalRules n m) (i : Fin n) (j : Fin m)
    (c : ZMod 5) (e : ℤ) (he : e = 1 ∨ e = -1)
    (h : ∀ w, A.eval i w = c + (e : ZMod 5) * w j) :
    j ∈ A.support i := by
  classical
  by_contra hn
  let w : Word m := Function.update 0 j 1
  have hv : A.eval i w = A.eval i 0 := by
    unfold eval
    congr 1
    funext l
    have hl : l.val ≠ j := fun he => hn (he ▸ l.property)
    simp [w, Function.update_of_ne hl]
  rw [h w, h 0] at hv
  rcases he with rfl | rfl
  · have hh : c + 1 = c := by simpa [w] using hv
    exact (show (1 : ZMod 5) ≠ 0 by decide)
      (add_left_cancel (show c + 1 = c + 0 by simpa only [add_zero] using hh))
  · have hh : c + (-1 : ZMod 5) = c := by simpa [w] using hv
    exact (show (-1 : ZMod 5) ≠ 0 by decide)
      (add_left_cancel (show c + (-1) = c + 0 by simpa only [add_zero] using hh))

theorem exists_of_locallyDetermined {K : ℕ} {D : Finset (Word n)} {b : Domain D → Word m}
    (h : LocallyDetermined K b) :
    ∃ A : LocalRules n m, (∀ i, (A.support i).card ≤ K) ∧ A.Decodes b := by
  classical
  choose J hJ hf using h
  let f (i : Fin n) (a : ↑(J i) → ZMod 5) :=
    if hx : ∃ x : Domain D, (fun j : ↑(J i) => b x j.val) = a then hx.choose.val i else 0
  refine ⟨⟨J, f⟩, hJ, ?_⟩
  intro x i
  change f i (fun j => b x j.val) = x.val i
  have hx : ∃ y : Domain D, (fun j : ↑(J i) => b y j.val) = (fun j => b x j.val) := ⟨x, rfl⟩
  rw [show f i (fun j => b x j.val) = hx.choose.val i from dite_eq_left hx]
  exact hf i hx.choose x (fun j hj => congrFun hx.choose_spec ⟨j, hj⟩)

theorem locallyDetermined {K : ℕ} {D : Finset (Word n)} {b : Domain D → Word m}
    (A : LocalRules n m) (hK : ∀ i, (A.support i).card ≤ K) (h : A.Decodes b) :
    LocallyDetermined K b := by
  intro i
  refine ⟨A.support i, hK i, fun x y hxy => ?_⟩
  have he : (fun j : ↑(A.support i) => b x j.val) = (fun j => b y j.val) :=
    funext (fun j => hxy j.val j.property)
  rw [← h x i, ← h y i]
  exact congrArg (A.rule i) he

noncomputable def projectedSupport {D : Finset (Word n)} {b : Domain D → Word m}
    {H : Finset (Fin m)} (S : HubSlice D b H) (A : LocalRules n m) (i : Fin n) :
    Finset (Fin (m-H.card)) :=
  Finset.univ.filter (fun j => (S.kept j).val ∈ A.support i)

@[simp] theorem mem_projectedSupport {D : Finset (Word n)} {b : Domain D → Word m}
    {H : Finset (Fin m)} (S : HubSlice D b H) (A : LocalRules n m) (i : Fin n)
    (j : Fin (m-H.card)) :
    j ∈ projectedSupport S A i ↔ (S.kept j).val ∈ A.support i := by
  simp [projectedSupport]

noncomputable def project {D : Finset (Word n)} {b : Domain D → Word m}
    {H : Finset (Fin m)} (S : HubSlice D b H) (A : LocalRules n m) :
    LocalRules n (m-H.card) := by
  classical
  exact ⟨projectedSupport S A, fun i u =>
    A.rule i (fun j =>
      if hj : j.val ∈ H then S.fixed ⟨j.val, hj⟩
      else u ⟨S.kept.symm ⟨j.val, hj⟩, by
        simpa only [mem_projectedSupport, Equiv.apply_symm_apply] using j.property⟩)⟩

theorem project_support_card {D : Finset (Word n)} {b : Domain D → Word m}
    {H : Finset (Fin m)} (S : HubSlice D b H) (A : LocalRules n m) (i : Fin n) :
    ((A.project S).support i).card ≤ (A.support i).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun j => (S.kept j).val)
  · intro j hj
    exact (mem_projectedSupport S A i j).mp hj
  · intro j _ l _ h
    exact S.kept.injective (Subtype.ext h)

theorem project_decodes {D : Finset (Word n)} {b : Domain D → Word m}
    {H : Finset (Fin m)} (S : HubSlice D b H) (A : LocalRules n m) (h : A.Decodes b) :
    (A.project S).Decodes S.projectedBin := by
  classical
  intro x i
  rw [← show (includeDomain S.subset x).val i = x.val i from rfl, ← h (includeDomain S.subset x) i]
  unfold eval project
  apply congrArg (A.rule i)
  funext j
  by_cases hj : j.val ∈ H
  · rw [dite_eq_left hj, S.common x ⟨j.val, hj⟩]
  · simp only [dite_eq_right hj, HubSlice.projectedBin, Equiv.apply_symm_apply]

end LocalRules

end SparseInverse
