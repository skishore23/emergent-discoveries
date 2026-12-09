import Publication.StructuralRounding.Source.Methods34Routes
import Publication.StructuralRounding.Source.Methods34Colored
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks

open scoped BigOperators
open LinearResidual (ExactRepair RepairWithin)

variable {n N : ℕ} {G : FourArcs n}

theorem sum_core_price (p : Fin n → ℚ) (enc : Token G ≃ Fin N) (D : Finset (Fin n)) :
    discardPrice (fun x => nativePrice p (enc.symm x)) (D.map (core enc)) =
      discardPrice p D := by
  unfold discardPrice
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  change nativePrice p (enc.symm (enc (.inl (.inl (.inr x))))) = p x
  rw [Equiv.symm_apply_apply]
  rfl

theorem positive_residual_price (p : Fin n → ℚ) (hp : ∀ x, 0 < p x) (x : Token G) :
    0 < nativePrice p x := by
  have hcap : 0 ≤ discardPrice p Finset.univ :=
    Finset.sum_nonneg (fun x _ => (hp x).le)
  rcases x with (x | b) | e
  · rcases x with a | x
    · exact add_pos_of_nonneg_of_pos hcap (by decide)
    · exact hp x
  · exact add_pos_of_nonneg_of_pos hcap (by decide)
  · exact add_pos_of_nonneg_of_pos hcap (by decide)

theorem price_core_or_high (p : Fin n → ℚ) (enc : Token G ≃ Fin N) (x : Fin N) :
    (∃ y, core enc y = x) ∨
      nativePrice p (enc.symm x) = discardPrice p Finset.univ + 1 := by
  cases hh : enc.symm x with
  | inl a =>
    rcases a with (a | y) | a
    · exact .inr rfl
    · left
      refine ⟨y,?_⟩
      change enc (.inl (.inl (.inr y))) = x
      rw [← hh,Equiv.apply_symm_apply]
    · exact .inr rfl
  | inr a => exact .inr rfl

theorem nonnegative_native_price (p : Fin n → ℚ) (hp : ∀ x, 0 ≤ p x) (x : Token G) :
    0 ≤ nativePrice p x := by
  have hcap : 0 ≤ discardPrice p Finset.univ := Finset.sum_nonneg (fun x _ => hp x)
  have hhigh := (add_pos_of_nonneg_of_pos hcap (by decide : (0 : ℚ) < 1)).le
  rcases x with (x | b) | e
  · rcases x with a | x
    · exact hhigh
    · exact hp x
  · exact hhigh
  · exact hhigh

theorem within_cap_core (p : Fin n → ℚ) (hp : ∀ x, 0 ≤ p x) (enc : Token G ≃ Fin N)
    (E : Finset (Fin N))
    (h : discardPrice (fun x => nativePrice p (enc.symm x)) E ≤ discardPrice p Finset.univ) :
    ∃ D : Finset (Fin n), E = D.map (core enc) := by
  let D := Finset.univ.filter (fun x => core enc x ∈ E)
  refine ⟨D,?_⟩
  ext x
  constructor
  · intro hx
    rcases price_core_or_high p enc x with ⟨y,hy⟩ | hhi
    · exact Finset.mem_map.mpr ⟨y,by simp [D,hy,hx],hy⟩
    · have hle : nativePrice p (enc.symm x) ≤
          discardPrice (fun x => nativePrice p (enc.symm x)) E := by
        have hh := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun a => nativePrice p (enc.symm a))
          (Finset.singleton_subset_iff.mpr hx) (fun a _ _ => nonnegative_native_price p hp _)
        simpa [discardPrice] using hh
      have hc := hle.trans h
      rw [hhi] at hc
      exact (not_le_of_gt (lt_add_of_pos_right _ (by decide : (0 : ℚ) < 1)) hc).elim
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hy).2

theorem native_separated_three_request_transport : NativeSeparatedThreeRequestTransport := by
  intro n G dag p hp
  obtain ⟨N,enc,w,q,hw,hq,guard,project,ord⟩ := host_realization dag
  let price (x : Fin N) := nativePrice p (enc.symm x)
  let cap := discardPrice p Finset.univ
  let s := enc (.inl (baseTerminal n 0))
  let t := enc (.inl (baseTerminal n 3))
  have forward (D : Finset (Fin n)) (hd : ThreeRequests G D) :
      ExactRepair w q (D.map (core enc)) ∧ discardPrice price (D.map (core enc)) = discardPrice p D :=
    ⟨(native_repair_core enc w q guard ord).mpr hd,sum_core_price p enc D⟩
  have backward (E : Finset (Fin N)) (he : discardPrice price E ≤ cap)
      (hr : ExactRepair w q E) :
      ∃ D : Finset (Fin n), ThreeRequests G D ∧ E = D.map (core enc) ∧
        discardPrice price E = discardPrice p D := by
    obtain ⟨D,hD⟩ := within_cap_core p hp enc E he
    exact ⟨D,(native_repair_core enc w q guard ord).mp (hD ▸ hr),hD,
      hD.symm ▸ sum_core_price p enc D⟩
  refine ⟨N,enc,w,q,hw,hq,guard,fun x => nonnegative_native_price p hp _,
    fun h x => positive_residual_price p h _,project,ord,
    forward,fun E _ _ => backward E,?_⟩
  intro budget hbudget
  constructor
  · rintro ⟨E,_,_,he,hr⟩
    obtain ⟨D,hd,_,hc⟩ := backward E (he.trans hbudget) hr
    exact ⟨D,hd,hc ▸ he⟩
  · rintro ⟨D,hd,hc⟩
    obtain ⟨hr,he⟩ := forward D hd
    refine ⟨D.map (core enc),?_,?_,?_,hr⟩
    · exact (mapped_delete_iff enc (.inl (baseTerminal n 0))).mpr trivial
    · exact (mapped_delete_iff enc (.inl (baseTerminal n 3))).mpr trivial
    · rw [he]; exact hc

theorem tripartite_native_separated_transport : TripartiteNativeSeparatedTransport := by
  intro n E color sym cross p hp
  obtain ⟨dag,cover⟩ := tripartite_three_requests n E color sym cross
  obtain ⟨N,enc,w,q,hw,hq,g,nn,pos,arc,ord,fwd,rev,budget⟩ :=
    native_separated_three_request_transport n (coloredHost E color) dag p hp
  refine ⟨N,enc,w,q,hw,hq,g,nn,pos,arc,ord,?_,?_,?_⟩
  · exact fun D h => fwd D ((cover D).mp h)
  · intro F hs ht hcap hf
    obtain ⟨D,hD,he,hc⟩ := rev F hs ht hcap hf
    exact ⟨D,(cover D).mpr hD,he,hc⟩
  · intro b hb
    exact (budget b hb).trans (exists_congr fun D => and_congr_left fun _ => (cover D).symm)

#print axioms native_separated_three_request_transport
#print axioms tripartite_native_separated_transport

end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.SeparatedMarks
