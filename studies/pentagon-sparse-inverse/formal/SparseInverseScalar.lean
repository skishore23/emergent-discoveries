import SparseInverseScalarLines

namespace SparseInverse

def IntegerLift {n : ℕ} (g : Word n → ZMod 5) : Prop :=
  ∃ f : Word n → ℤ, (∀ x, (f x : ZMod 5) = g x) ∧
    ∀ x y, Coarse x y → f y - f x = increment (g x) (g y)

theorem projection_or_integer_lift (n : ℕ) (g : Word n → ZMod 5) (hg : ScalarPreserves g) :
    SignedProjection g ∨ IntegerLift g := by
  induction n with
  | zero =>
    right
    refine ⟨fun _ => (g 0).val, ?_, ?_⟩
    · intro x
      have hx : x = 0 := Subsingleton.elim _ _
      subst x
      simp
    · intro x y _
      rw [show y = x from Subsingleton.elim _ _, sub_self, increment_self]
  | succ n ih =>
    by_cases hz : ∀ x, headPrefix g x 5 = 0
    · let g₀ (x : Word n) := g (Fin.cons 0 x)
      have hg₀ : ScalarPreserves g₀ := fun x y hxy =>
        hg _ _ (coarse_cons (near_refl 0) hxy)
      rcases ih g₀ hg₀ with proj | lift
      · left
        obtain ⟨i, c, e, he, hp⟩ := proj
        apply projection_of_line hg i.succ (Fin.cons 0 (0 : Word n)) c e he
        intro a
        rw [← Fin.cons_update]
        exact (hp (Function.update (0 : Word n) i a)).trans (by simp)
      · right
        obtain ⟨f, hc, hstep⟩ := lift
        let F (w : Word (n+1)) := f (Fin.tail w) + headPrefix g (Fin.tail w) (w 0).val
        refine ⟨F, ?_, ?_⟩
        · intro w
          change ((f (Fin.tail w) + headPrefix g (Fin.tail w) (w 0).val : ℤ) : ZMod 5) = g w
          rw [Int.cast_add, hc, headPrefix_cast hg, ZMod.natCast_zmod_val,
            Fin.cons_self_tail]
          dsimp [g₀]
          abel
        · intro w v hwv
          have hx : Coarse (Fin.tail w) (Fin.tail v) := fun i => hwv i.succ
          have ha : Near (w 0) (v 0) := hwv 0
          have hh := headPrefix_horizontal hz (Fin.tail w) (w 0) (v 0) ha hg
          have hv := headPrefix_vertical hg hx (v 0).val
          rw [ZMod.natCast_zmod_val] at hv
          have ht := hstep _ _ hx
          change f (Fin.tail v) - f (Fin.tail w) =
            increment (g (Fin.cons 0 (Fin.tail w))) (g (Fin.cons 0 (Fin.tail v))) at ht
          have ht' := increment_triangle
            (hg _ _ (coarse_cons ha (coarse_refl (Fin.tail w))))
            (hg _ _ (coarse_cons (near_refl (v 0)) hx))
            (hg _ _ (coarse_cons ha hx))
          rw [Fin.cons_self_tail, Fin.cons_self_tail] at ht'
          rw [Fin.cons_self_tail] at hh hv
          change (f (Fin.tail v) + headPrefix g (Fin.tail v) (v 0).val) -
            (f (Fin.tail w) + headPrefix g (Fin.tail w) (w 0).val) = _
          omega
    · push Not at hz
      obtain ⟨x, hx⟩ := hz
      exact Or.inl (projection_of_head_winding hg x hx)

theorem integer_lift_image_card {n : ℕ} {g : Word n → ZMod 5} (h : IntegerLift g) :
    (Finset.univ.image g).card ≤ 3 := by
  classical
  obtain ⟨f, hc, hstep⟩ := h
  have diam (x y : Word n) : f y - f x ≤ 2 := by
    obtain ⟨z, hxz, hzy⟩ := coarse_midpoint x y
    have h₁ := hstep x z hxz
    have h₂ := hstep z y hzy
    have h₃ := increment_bounds (g x) (g z)
    have h₄ := increment_bounds (g z) (g y)
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ f
    (show (Finset.univ : Finset (Word n)).Nonempty from ⟨0, Finset.mem_univ _⟩)
  let a := f x
  let I := Finset.Icc a (a+2)
  have hsub : Finset.univ.image g ⊆ I.image (fun z : ℤ => (z : ZMod 5)) := by
    intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨f w, Finset.mem_Icc.mpr
      ⟨hx w (Finset.mem_univ _), by have hh := diam x w; dsimp [a]; omega⟩, hc w⟩
  apply (Finset.card_le_card hsub).trans (Finset.card_image_le.trans _)
  simp [I, Int.card_Icc]
  omega

/-- Scalars preserving full coarse pentagon confusability are signed coordinate
projections with a translation, or use at most three labels. -/
theorem scalar_classification {n : ℕ} (g : Word n → ZMod 5) (hg : ScalarPreserves g) :
    SignedProjection g ∨ (Finset.univ.image g).card ≤ 3 :=
  (projection_or_integer_lift n g hg).imp_right integer_lift_image_card

/-- Scalar classification in terms of the pinned native distinction relation. -/
theorem scalar_classification_native {n : ℕ} (g : Word n → ZMod 5)
    (hg : ∀ x y, ¬ NativeDistinguishable x y → cyclicDistance (g y - g x) ≤ 1) :
    SignedProjection g ∨ (Finset.univ.image g).card ≤ 3 :=
  scalar_classification g fun x y h =>
    (near_iff_distance (g x) (g y)).mpr (hg x y ((coarse_iff_confusable x y).mp h))

end SparseInverse

#print axioms SparseInverse.scalar_classification
#print axioms SparseInverse.scalar_classification_native
