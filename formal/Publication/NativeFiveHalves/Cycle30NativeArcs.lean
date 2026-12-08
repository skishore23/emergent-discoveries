import Publication.NativeFiveHalves.Cycle30SumDeletionGeometry

open scoped BigOperators

namespace Emergent.BoundedFanIn.SumDeletionProof

def arcOffset {A : ℕ} (t x : Fin A) : ℕ :=
  if t.val ≤ x.val then x.val-t.val else x.val+A-t.val

def inArc {A : ℕ} (B : ℕ) (t x : Fin A) : Prop := arcOffset t x < B

instance {A : ℕ} (B : ℕ) (t x : Fin A) : Decidable (inArc B t x) := by
  unfold inArc
  infer_instance

theorem arc_conf {A B : ℕ} (hB : 0 < B) {t x y : Fin A}
    (hx : inArc B t x) (hy : inArc B t y) : (fraction A B hB).conf x y := by
  have main (x y : Fin A) (hxy : x.val ≤ y.val)
      (hx : inArc B t x) (hy : inArc B t y) :
      (fraction A B hB).conf x y := by
    change max x.val y.val - min x.val y.val < B ∨
      A - (max x.val y.val - min x.val y.val) < B
    rw [max_eq_right hxy,min_eq_left hxy]
    unfold inArc arcOffset at hx hy
    by_cases htx : t.val ≤ x.val
    · have hty := htx.trans hxy
      rw [ite_eq_left htx] at hx
      rw [ite_eq_left hty] at hy
      omega
    · rw [ite_eq_right htx] at hx
      by_cases hty : t.val ≤ y.val
      · rw [ite_eq_left hty] at hy
        right
        omega
      · rw [ite_eq_right hty] at hy
        omega
  rcases le_total x.val y.val with hh | hh
  · exact main x y hh hx hy
  · exact (fraction A B hB).symm y x (main y x hh hy hx)

private noncomputable def offsetEquiv {A : ℕ} (x : Fin A) : Fin A ≃ Fin A :=
  Equiv.ofBijective (fun t => ⟨arcOffset t x,by
    unfold arcOffset
    split <;> have := t.isLt <;> have := x.isLt <;> omega⟩) (by
    apply Finite.injective_iff_bijective.mp
    intro t u h
    have hh := congrArg Fin.val h
    change arcOffset t x = arcOffset u x at hh
    apply Fin.ext
    unfold arcOffset at hh
    split at hh <;> split at hh <;> have := t.isLt <;> have := u.isLt <;> omega)

theorem arc_count {A B : ℕ} (hAB : B ≤ A) (x : Fin A) :
    ∑ t : Fin A, (if inArc B t x then (1 : ℕ) else 0) = B := by
  classical
  calc
    _ = ∑ j : Fin A, (if j.val < B then (1 : ℕ) else 0) :=
      Fintype.sum_equiv (offsetEquiv x) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      let f : Fin B ↪ Fin A := ⟨Fin.castLE hAB,fun i j h =>
        Fin.ext (congrArg (fun x : Fin A => x.val) h)⟩
      have hh : (Finset.univ.filter (fun j : Fin A => j.val < B)) =
          (Finset.univ : Finset (Fin B)).map f := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
        constructor
        · intro h
          exact ⟨⟨j.val,h⟩,rfl⟩
        · rintro ⟨i,rfl⟩
          exact i.isLt
      simp [hh]

theorem two_arc_weight_bound {A₀ B₀ A₁ B₁ : ℕ}
    (h₀ : 0 < B₀) (h₁ : 0 < B₁) (ha₀ : B₀ ≤ A₀) (ha₁ : B₁ ≤ A₁)
    (f₀ : Chart → Fin A₀) (f₁ : Chart → Fin A₁)
    (hex : ∀ p q : Chart, (fraction A₀ B₀ h₀).conf (f₀ p) (f₀ q) →
      (fraction A₁ B₁ h₁).conf (f₁ p) (f₁ q) → pairConf p.val q.val) :
    30 * (B₀*B₁) ≤ 5 * (A₀*A₁) := by
  classical
  let x (t : Fin A₀) (p : Chart) := if inArc B₀ t (f₀ p) then (1 : ℕ) else 0
  let y (u : Fin A₁) (p : Chart) := if inArc B₁ u (f₁ p) then (1 : ℕ) else 0
  have hrow (t : Fin A₀) (u : Fin A₁) :
      ∑ p : Chart, (x t p * y u p) * weight p ≤ 5 := by
    let s := Finset.univ.filter (fun p : Chart => inArc B₀ t (f₀ p) ∧ inArc B₁ u (f₁ p))
    have hh (p : Chart) : (x t p * y u p) * weight p =
        if inArc B₀ t (f₀ p) ∧ inArc B₁ u (f₁ p) then weight p else 0 := by
      by_cases hp : inArc B₀ t (f₀ p) <;> by_cases hq : inArc B₁ u (f₁ p) <;>
        simp [x,y,hp,hq]
    simp only [hh, ← Finset.sum_filter]
    apply clique_weight s
    intro p hp q hq
    have hpa := (Finset.mem_filter.mp hp).2
    have hqa := (Finset.mem_filter.mp hq).2
    exact hex p q (arc_conf h₀ hpa.1 hqa.1) (arc_conf h₁ hpa.2 hqa.2)
  have hsum :
      ∑ t : Fin A₀, ∑ u : Fin A₁, ∑ p : Chart, (x t p * y u p) * weight p =
        (∑ p : Chart, weight p) * (B₀*B₁) := by
    calc
      _ = ∑ p : Chart, ∑ t : Fin A₀, ∑ u : Fin A₁, (x t p * y u p) * weight p := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin A₁)))
          (t := (Finset.univ : Finset Chart))]
        rw [Finset.sum_comm]
      _ = ∑ p : Chart, weight p * (B₀*B₁) := by
        apply Finset.sum_congr rfl
        intro p _
        have hx : ∑ t, x t p = B₀ := arc_count ha₀ _
        have hy : ∑ u, y u p = B₁ := arc_count ha₁ _
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hy]
        rw [hx]
        ac_rfl
      _ = _ := by rw [Finset.sum_mul]
  rw [← total_weight, ← hsum]
  calc
    _ ≤ ∑ _t : Fin A₀, ∑ _u : Fin A₁, (5 : ℕ) :=
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => hrow t u
    _ = _ := by simp; ac_rfl

#print axioms two_arc_weight_bound

end Emergent.BoundedFanIn.SumDeletionProof
