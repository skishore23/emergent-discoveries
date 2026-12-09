import PrimeAffineGeometry
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection

namespace PrimeAffine

variable {p q n m : ℕ} [Fact (Nat.Prime p)]
variable {x₀ : Word p n} {V : Submodule (ZMod p) (Word p n)}
variable {b : Word p m} {L : V →ₗ[ZMod p] Word p m}
variable {offset : Domain x₀ V → Fin m → ℝ}

private def point (v : V) : Domain x₀ V :=
  ⟨x₀ + v, by simpa only [add_comm x₀, add_sub_cancel_right] using v.property⟩

private theorem point_sub (u v : V) : (point (x₀ := x₀) v).val - (point (x₀ := x₀) u).val =
    (v - u : V).val := by
  change x₀ + v.val - (x₀ + u.val) = v.val - u.val
  abel

private theorem bin_point (v : V) : bin b L (point (x₀ := x₀) v) = b + L v := by
  unfold bin
  congr 2
  apply Subtype.ext
  change x₀ + v.val - x₀ = v.val
  abel

private theorem step_separates (hq : 1 ≤ q) (h : Preserves q b L offset)
    {v : V} (hv : NativeDistinguishable q 0 v.val) (u : V) :
    ∃ i, q ≤ cyclicDistance (L v i) ∧
      ((L v i).val = q → offset (point u) i < offset (point (u + v)) i) ∧
      ((L v i).val = p - q → offset (point (u + v)) i < offset (point u) i) := by
  have hd := point_sub (x₀ := x₀) u (u + v)
  rw [add_sub_cancel_left] at hd
  have hd' : NativeDistinguishable q (point (x₀ := x₀) u).val
      (point (x₀ := x₀) (u + v)).val := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, by simpa only [Pi.zero_apply, sub_zero, ← hd, Pi.sub_apply] using hi⟩
  obtain ⟨i, hi⟩ := h.2 _ _ hd'
  have hb : bin b L (point (x₀ := x₀) (u + v)) i -
      bin b L (point (x₀ := x₀) u) i = L v i := by
    simp only [bin_point, map_add, Pi.add_apply]
    abel
  have := separatedBins (h.1 (point u) i) (h.1 (point (u + v)) i) hq hi
  rw [hb] at this
  exact ⟨i, this⟩

private theorem bin_injective (hq : 1 ≤ q) (hpq : 2 * q < p) (h : Preserves q b L offset) :
    Function.Injective L := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hn
  have hv' : v.val ≠ 0 := fun he => hn (Subtype.ext he)
  obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := by
    by_contra! hn'
    exact hv' (funext hn')
  let c : ZMod p := (q : ZMod p) / v.val i
  have hc : NativeDistinguishable q 0 (c • v : V).val := by
    refine ⟨i, ?_⟩
    change q ≤ cyclicDistance (c * v.val i - 0)
    rw [sub_zero, show c * v.val i = (q : ZMod p) from div_mul_cancel₀ _ hi]
    unfold cyclicDistance
    rw [ZMod.val_natCast_of_lt (show q < p by omega)]
    exact le_min le_rfl (by omega)
  obtain ⟨j, hj, _, _⟩ := step_separates hq h hc 0
  have hz : L (c • v) = 0 := by rw [map_smul, LinearMap.mem_ker.mp hv, smul_zero]
  simp [hz, cyclicDistance] at hj
  omega

omit [Fact (Nat.Prime p)] in
private theorem no_closed_increase (hp : 0 < p) (f : ℕ → ℝ) (he : f p = f 0)
    (hs : ∀ k, f k < f (k + 1)) : False := by
  have hm : StrictMono f := strictMono_nat_of_lt_succ hs
  exact (ne_of_lt (hm hp)) he.symm

theorem inverse_threshold (hq : 1 ≤ q) (h : Preserves q b L offset)
    {v : V} (hw : AtMostOneThreshold q (L v)) :
    ∀ i, cyclicDistance (v.val i) < q := by
  intro i
  by_contra! hn
  have hd : NativeDistinguishable q 0 v.val := ⟨i, by simpa using hn⟩
  obtain ⟨j, hj, _, _⟩ := step_separates hq h hd 0
  have hj' := le_antisymm (hw.1 j) hj
  let f (k : ℕ) := offset (point ((k : ZMod p) • v)) j
  have he : f p = f 0 := by simp [f]
  have hs (k : ℕ) :
      ((L v j).val = q → f k < f (k + 1)) ∧
      ((L v j).val = p - q → f (k + 1) < f k) := by
    obtain ⟨l, hl, hs, ht⟩ := step_separates hq h hd ((k : ZMod p) • v)
    have hlj := hw.2 l j (le_antisymm (hw.1 l) hl) hj'
    subst l
    simpa [f, Nat.cast_add, add_smul] using And.intro hs ht
  have ha : (L v j).val = q ∨ (L v j).val = p - q := by
    unfold cyclicDistance at hj'
    have hv := ZMod.val_lt (L v j)
    omega
  rcases ha with ha | ha
  · exact no_closed_increase (NeZero.pos p) f he (fun k => (hs k).1 ha)
  · exact no_closed_increase (NeZero.pos p) (fun k => -f k)
      (congrArg Neg.neg he) (fun k => neg_lt_neg ((hs k).2 ha))

theorem statement_of_matrixStatement (matrix : matrixStatement) : statement := by
  intro p q n m inst hq hpq x₀ V b L offset h
  have hq' : 1 ≤ q := by omega
  have hL := bin_injective hq' hpq h
  let W := LinearMap.range L
  let E : V ≃ₗ[ZMod p] W := LinearEquiv.ofInjective L hL
  let r := Module.finrank (ZMod p) (Word p m ⧸ W)
  let A : Word p m →ₗ[ZMod p] Word p r :=
    (Module.finBasis (ZMod p) (Word p m ⧸ W)).equivFun.toLinearMap.comp W.mkQ
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let Λ : Word p m →ₗ[ZMod p] Word p n :=
    V.subtype.comp (E.symm.toLinearMap.comp (W.projectionOnto U hU))
  have recover (w : Word p m) (hw : A w = 0) : ∃ v : V, L v = w ∧ Λ w = v.val := by
    have hw' : W.mkQ w = 0 :=
      (Module.finBasis (ZMod p) (Word p m ⧸ W)).equivFun.injective (by simpa [A] using hw)
    have hw'' : w ∈ W := by simpa using (LinearMap.mem_ker.mpr hw' : w ∈ LinearMap.ker W.mkQ)
    let z : W := ⟨w, hw''⟩
    refine ⟨E.symm z, ?_, ?_⟩
    · exact congrArg Subtype.val (E.apply_symm_apply z)
    · change (E.symm (W.projectionOnto U hU z.val)).val = _
      rw [Submodule.projectionOnto_apply_left]
  have hc (w) (hw : A w = 0) (hz : Λ w = 0) : w = 0 := by
    obtain ⟨v, hv, hv'⟩ := recover w hw
    have : v = 0 := Subtype.ext (hv'.symm.trans hz)
    simp [← hv, this]
  have ht (w) (hw : A w = 0) (ht : AtMostOneThreshold q w) :
      ∀ i, cyclicDistance (Λ w i) < q := by
    obtain ⟨v, hv, hv'⟩ := recover w hw
    rw [← hv] at ht
    rw [hv']
    exact inverse_threshold hq' h ht
  have hb := matrix p q n m r hq hpq A Λ hc ht
  have hr : r + Module.finrank (ZMod p) V = m := by
    have hh := W.finrank_quotient_add_finrank
    rw [← E.finrank_eq, Module.finrank_pi_fintype] at hh
    simpa using hh
  dsimp
  constructor
  · omega
  · calc
      _ ≤ (4 * p * q) * r + (4 * p * q) * Module.finrank (ZMod p) V :=
        Nat.add_le_add_right hb _
      _ = _ := by rw [← Nat.mul_add, hr]

end PrimeAffine

#print axioms PrimeAffine.statement_of_matrixStatement
