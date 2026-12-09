import SparseInverseSpec
import WindowLoss

open Finset

namespace SparseInverseCount

private theorem adjacent_lift {s a : Letter} (ha : a ∈ adjacent s)
    {u : ℝ} (hu : 0 ≤ u ∧ u < 1/5) :
    ∃ t : Bool, (s.val : ℝ)/5 ≤ (a.val : ℝ)/5 + u + (if t then 1 else 0) ∧
      (a.val : ℝ)/5 + u + (if t then 1 else 0) < ((s.val : ℝ)+2)/5 := by
  simp only [adjacent, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨false, by simp; linarith [hu.1], by simp; linarith [hu.2]⟩
  · have hcast : ((s.val + 1 : ℕ) : Letter) = s+1 := by simp
    have hv : (s+1).val = (s.val+1)%5 := by
      rw [← hcast, ZMod.val_natCast]
    have hs : s.val < 5 := ZMod.val_lt _
    by_cases h : s.val+1 < 5
    · have hreal : ((s+1).val : ℝ) = (s.val : ℝ)+1 := by
        exact_mod_cast (hv.trans (Nat.mod_eq_of_lt h))
      exact ⟨false, by simp [hreal]; linarith [hu.1], by simp [hreal]; linarith [hu.2]⟩
    · have ha0 : (s+1).val = 0 := by omega
      have ha4 : s.val = 4 := by omega
      exact ⟨true, by simp [ha0,ha4]; linarith [hu.1],
        by simp [ha0,ha4]; linarith [hu.2]⟩

/-- All pairs in a common output window are confusable at their actual positions. -/
theorem actual_window_confusable {s a b : Letter} (ha : a ∈ adjacent s) (hb : b ∈ adjacent s)
    {u v : ℝ} (hu : 0 ≤ u ∧ u < 1/5) (hv : 0 ≤ v ∧ v < 1/5) :
    ¬ (2/5 < |(a.val : ℝ)/5 + u - ((b.val : ℝ)/5 + v)| ∧
      |(a.val : ℝ)/5 + u - ((b.val : ℝ)/5 + v)| < 1-2/5) := by
  obtain ⟨α, hlα, huα⟩ := adjacent_lift ha hu
  obtain ⟨β, hlβ, huβ⟩ := adjacent_lift hb hv
  rintro ⟨hl, hh⟩
  have hlow := (abs_lt.mp hh).1
  have hupp := (abs_lt.mp hh).2
  cases α <;> cases β <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hlα huα hlβ huβ
  · exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hl
  · linarith
  · linarith
  · exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hl

theorem common_start {a b : Letter} (h : SparseInverse.cyclicDistance (b-a) < 2) :
    ∃ s, a ∈ adjacent s ∧ b ∈ adjacent s := by
  have hv : (b-a).val < 5 := ZMod.val_lt _
  unfold SparseInverse.cyclicDistance at h
  have cases' : (b-a).val = 0 ∨ (b-a).val = 1 ∨ (b-a).val = 4 := by omega
  rcases cases' with h₀ | h₁ | h₄
  · have he : b-a = 0 := ZMod.val_injective 5 (by simpa using h₀)
    have hab : b = a := sub_eq_zero.mp he
    exact ⟨a, by simp [adjacent], by simp [adjacent,hab]⟩
  · have he : b-a = 1 := ZMod.val_injective 5 (h₁.trans (by decide : (1 : Letter).val = 1).symm)
    have hab : b = a+1 := by rw [sub_eq_iff_eq_add] at he; simpa [add_comm] using he
    exact ⟨a, by simp [adjacent], by simp [adjacent,hab]⟩
  · have he : b-a = -1 := ZMod.val_injective 5
      (h₄.trans (by decide : (-1 : Letter).val = 4).symm)
    have hab : a = b+1 := by
      have he' : a-b = 1 := by rw [← neg_sub, he, neg_neg]
      rw [sub_eq_iff_eq_add] at he'
      simpa [add_comm] using he'
    exact ⟨b, by simp [adjacent,hab], by simp [adjacent]⟩

section

variable {n m : ℕ} {R : Type*}
variable {D : Finset (SparseInverse.Word n)}
variable {bins : SparseInverse.Domain D → SparseInverse.Word m}
variable {offset : SparseInverse.Domain D → Fin m → ℝ}

def occupiedBins (bins : SparseInverse.Domain D → SparseInverse.Word m) :
    Finset (SparseInverse.Word m) := univ.image bins

/-- Two explicitly conflicting local assignments cannot both occur under
the same full window, even if the original offsets vary by whole word. -/
theorem chart_localLoss (hchart : SparseInverse.Preserves bins offset)
    (J : R → Finset (Fin m)) (i : R → Fin n)
    (rule : ∀ r, Word (↥(J r)) → Letter)
    (hrule : ∀ x r, rule r (restrictTo J r (bins x)) = x.val (i r))
    (pattern a b : ∀ r, Word (↥(J r)))
    (ha : ∀ r, a r ∈ window (pattern r)) (hb : ∀ r, b r ∈ window (pattern r))
    (hbad : ∀ r, 2 ≤ SparseInverse.cyclicDistance (rule r (b r) - rule r (a r))) :
    LocalLoss J (occupiedBins bins) pattern := by
  classical
  apply localLoss_of_conflict J a b ha hb
  intro w r _ x hx y hy hxa hyb
  obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
  have hdist : SparseInverse.NativeDistinguishable u.val v.val := by
    refine ⟨i r, ?_⟩
    rw [← hrule u r, ← hrule v r, hxa, hyb]
    exact hbad r
  obtain ⟨j,hj⟩ := hchart.2 u v hdist
  exact actual_window_confusable
    (Fintype.mem_piFinset.mp (mem_inter.mp hx).2 j)
    (Fintype.mem_piFinset.mp (mem_inter.mp hy).2 j)
    (hchart.1 u j) (hchart.1 v j) hj

theorem chart_coarse_loss [Fintype R] [DecidableEq R] (hinj : Function.Injective bins)
    (hchart : SparseInverse.Preserves bins offset)
    (J : R → Finset (Fin m)) (i : R → Fin n)
    (rule : ∀ r, Word (↥(J r)) → Letter)
    (hrule : ∀ x r, rule r (restrictTo J r (bins x)) = x.val (i r))
    (pattern a b : ∀ r, Word (↥(J r)))
    (ha : ∀ r, a r ∈ window (pattern r)) (hb : ∀ r, b r ∈ window (pattern r))
    (hbad : ∀ r, 2 ≤ SparseInverse.cyclicDistance (rule r (b r) - rule r (a r)))
    (hd : ∀ r s, r ≠ s → Disjoint (J r) (J s))
    {K : ℕ} (hK : ∀ r, (J r).card ≤ K) :
    D.card * (10^K)^(Fintype.card R) ≤ 5^m * (10^K-1)^(Fintype.card R) := by
  have hc : (occupiedBins bins).card = D.card := by
    simp [occupiedBins, card_image_of_injective _ hinj]
  simpa only [hc, Fintype.card_fin] using
    coarse_loss J hd hK (chart_localLoss hchart J i rule hrule pattern a b ha hb hbad)

theorem chart_coarse_loss_of_adjacent_witnesses [Fintype R] [DecidableEq R]
    (hinj : Function.Injective bins) (hchart : SparseInverse.Preserves bins offset)
    (J : R → Finset (Fin m)) (i : R → Fin n)
    (rule : ∀ r, Word (↥(J r)) → Letter)
    (hrule : ∀ x r, rule r (restrictTo J r (bins x)) = x.val (i r))
    (a b : ∀ r, Word (↥(J r)))
    (hab : ∀ r j, SparseInverse.cyclicDistance (b r j - a r j) < 2)
    (hbad : ∀ r, 2 ≤ SparseInverse.cyclicDistance (rule r (b r) - rule r (a r)))
    (hd : ∀ r s, r ≠ s → Disjoint (J r) (J s))
    {K : ℕ} (hK : ∀ r, (J r).card ≤ K) :
    D.card * (10^K)^(Fintype.card R) ≤ 5^m * (10^K-1)^(Fintype.card R) := by
  classical
  choose pattern ha hb using fun r j => common_start (hab r j)
  exact chart_coarse_loss hinj hchart J i rule hrule pattern a b
    (fun r => Fintype.mem_piFinset.mpr (ha r))
    (fun r => Fintype.mem_piFinset.mpr (hb r)) hbad hd hK

/-- Apply the disjoint-window bound to a greedy subfamily of the specified bad rules. -/
theorem chart_bad_rules_loss (hinj : Function.Injective bins)
    (hchart : SparseInverse.Preserves bins offset)
    (J : Fin n → Finset (Fin m)) (B : Finset (Fin n)) (K d : ℕ)
    (rule : ∀ i, Word (↥(J i)) → Letter)
    (hrule : ∀ x i, rule i (restrictTo J i (bins x)) = x.val i)
    (hK : ∀ i ∈ B, (J i).card ≤ K)
    (hdegree : ∀ j, (B.filter fun i => j ∈ J i).card ≤ d)
    (hbad : ∀ i ∈ B, ∃ a b : Word (↥(J i)),
      (∀ j, SparseInverse.cyclicDistance (b j - a j) < 2) ∧
        2 ≤ SparseInverse.cyclicDistance (rule i b - rule i a)) :
    ∃ r : ℕ, B.card ≤ K*d*r ∧ D.card * (10^K)^r ≤ 5^m * (10^K-1)^r := by
  classical
  have hne : ∀ i ∈ B, (J i).Nonempty := by
    intro i hi
    obtain ⟨a,b,_,h⟩ := hbad i hi
    by_contra hn
    have he : a = b := by
      funext j
      exact (hn ⟨j.val,j.property⟩).elim
    simp [he, SparseInverse.cyclicDistance] at h
  obtain ⟨P,hPB,hdis,hsize⟩ := greedy_disjoint J B K d hne hK hdegree
  let J' (i : ↥P) := J i.val
  choose a b hab hsep using fun i : ↥P => hbad i.val (hPB i.property)
  refine ⟨P.card, hsize, ?_⟩
  have hc := chart_coarse_loss_of_adjacent_witnesses hinj hchart J'
    (fun i => i.val) (fun i => rule i.val) (fun x i => hrule x i.val)
    a b hab hsep (fun i j hn =>
      hdis i.val i.property j.val j.property (fun h => hn (Subtype.ext h)))
    (fun i => hK i.val (hPB i.property))
  simpa only [Fintype.card_coe] using hc

end

end SparseInverseCount
