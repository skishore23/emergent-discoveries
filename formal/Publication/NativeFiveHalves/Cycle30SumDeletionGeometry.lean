import Publication.NativeFiveHalves.Cycle28SumDeletionStatement

open scoped BigOperators

namespace Emergent.BoundedFanIn.SumDeletionProof

def good (p : Fin 5 × Fin 5) : Prop := (p.1.val + p.2.val) % 5 ≠ 0

instance (p : Fin 5 × Fin 5) : Decidable (good p) := by
  unfold good
  infer_instance

abbrev Chart := {p : Fin 5 × Fin 5 // good p}

def toWord (p : Chart) : sumDeletionTwo.Vertex :=
  ⟨![p.val.1,p.val.2],by simpa [Fin.sum_univ_two,good] using p.property⟩

def ofWord (u : sumDeletionTwo.Vertex) : Chart :=
  ⟨(u.val 0,u.val 1),by simpa [Fin.sum_univ_two,good] using u.property⟩

@[simp] theorem of_toWord (p : Chart) : ofWord (toWord p) = p := rfl

@[simp] theorem to_ofWord (u : sumDeletionTwo.Vertex) : toWord (ofWord u) = u := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

def smallConf (x y : Fin 5) : Prop :=
  (max x.val y.val - min x.val y.val) < 2 ∨
    5 - (max x.val y.val - min x.val y.val) < 2

instance (x y : Fin 5) : Decidable (smallConf x y) := by
  unfold smallConf
  infer_instance

def pairConf (x y : Fin 5 × Fin 5) : Prop := smallConf x.1 y.1 ∧ smallConf x.2 y.2

instance (x y : Fin 5 × Fin 5) : Decidable (pairConf x y) := by
  unfold pairConf
  infer_instance

theorem word_conf_iff (p q : Chart) :
    sumDeletionTwo.conf (toWord p) (toWord q) ↔ pairConf p.val q.val := by
  constructor
  · intro h
    exact ⟨h 0,h 1⟩
  · rintro ⟨h₀,h₁⟩ i
    fin_cases i
    · exact h₀
    · exact h₁

def weight (p : Chart) : ℕ :=
  if (p.val.1.val+p.val.2.val)%5 = 1 ∨ (p.val.1.val+p.val.2.val)%5 = 4 then 2 else 1

theorem chart_card : Fintype.card Chart = 20 := by decide

theorem total_weight : ∑ p : Chart, weight p = 30 := by decide

def inPair (a x : Fin 5) : Prop := x = a ∨ x.val = (a.val+1)%5

instance (a x : Fin 5) : Decidable (inPair a x) := by
  unfold inPair
  infer_instance

def inBox (a b : Fin 5) (p : Chart) : Prop := inPair a p.val.1 ∧ inPair b p.val.2

instance (a b : Fin 5) (p : Chart) : Decidable (inBox a b p) := by
  unfold inBox
  infer_instance

private theorem left_right_conf {a x : Fin 5} (h : smallConf a x) :
    inPair a x ∨ inPair x a := by
  have hcheck : ∀ a x : Fin 5, smallConf a x → inPair a x ∨ inPair x a := by decide
  exact hcheck a x h

private theorem clique_orient {a b x : Fin 5}
    (hb : inPair b a) (hne : ¬ inPair a b)
    (ha : smallConf a x) (hx : smallConf b x) : inPair b x := by
  have hcheck : ∀ a b x : Fin 5, inPair b a → ¬ inPair a b →
      smallConf a x → smallConf b x → inPair b x := by decide
  exact hcheck a b x hb hne ha hx

private theorem clique_in_pair (s : Finset (Fin 5))
    (h : ∀ x ∈ s, ∀ y ∈ s, smallConf x y) : ∃ a, ∀ x ∈ s, inPair a x := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨a,ha⟩ := hn
    by_cases hh : ∀ x ∈ s, inPair a x
    · exact ⟨a,hh⟩
    · push Not at hh
      obtain ⟨b,hb,hba⟩ := hh
      have hab := (left_right_conf (h a ha b hb)).resolve_left hba
      exact ⟨b,fun x hx => clique_orient hab hba (h a ha x hx) (h b hb x hx)⟩
  · exact ⟨0,fun x hx => False.elim (hn ⟨x,hx⟩)⟩

private theorem box_weight (a b : Fin 5) :
    ∑ p ∈ Finset.univ.filter (inBox a b), weight p ≤ 5 := by
  have hcheck : ∀ a b : Fin 5, ∑ p ∈ Finset.univ.filter (inBox a b), weight p ≤ 5 := by decide
  exact hcheck a b

theorem clique_weight (s : Finset Chart) (h : ∀ p ∈ s, ∀ q ∈ s, pairConf p.val q.val) :
    ∑ p ∈ s, weight p ≤ 5 := by
  classical
  have hh (π : Chart → Fin 5)
      (hp : ∀ p q : Chart, pairConf p.val q.val → smallConf (π p) (π q)) :
      ∃ a, ∀ p ∈ s, inPair a (π p) := by
    obtain ⟨a,ha⟩ := clique_in_pair (s.image π) (by
      intro x hx y hy
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hy
      exact hp _ _ (h p hp' q hq'))
    exact ⟨a,fun p hp => ha _ (Finset.mem_image_of_mem _ hp)⟩
  obtain ⟨a,ha⟩ := hh (fun p => p.val.1) (fun _ _ h => h.1)
  obtain ⟨b,hb⟩ := hh (fun p => p.val.2) (fun _ _ h => h.2)
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha p hp,hb p hp⟩)
    (fun _ _ _ => Nat.zero_le _)).trans (box_weight a b)

def boxCode (p : Fin 5 × Fin 5) : Fin 8 :=
  if p.1.val < 2 then
    if p.2.val < 2 then 0 else if p.2.val < 4 then 1 else 2
  else if p.1.val < 4 then
    if p.2.val < 2 then 3 else if p.2.val < 4 then 4 else 5
  else
    if p.2.val = 0 ∨ p.2.val = 4 then 6 else 7

theorem boxCode_conf (p q : Chart) (h : boxCode p.val = boxCode q.val) :
    pairConf p.val q.val := by
  have hcheck : ∀ p q : Chart, boxCode p.val = boxCode q.val → pairConf p.val q.val := by decide
  exact hcheck p q h

def bitCode (k : Fin 8) (i : Fin 3) : Bool :=
  (k.val / 2^i.val)%2 = 1

theorem bitCode_inj : Function.Injective bitCode := by
  have h : ∀ k l : Fin 8, (∀ i, bitCode k i = bitCode l i) → k = l := by decide
  exact fun k l hkl => h k l (congrFun hkl)

#print axioms clique_weight
#print axioms boxCode_conf

end Emergent.BoundedFanIn.SumDeletionProof
