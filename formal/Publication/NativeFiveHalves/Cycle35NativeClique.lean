import Publication.NativeFiveHalves.Spec
import Publication.NativeFiveHalves.Cycle30NativeArcs

open scoped BigOperators
open Emergent.BoundedFanIn.SumDeletionProof (arcOffset)

namespace Emergent.BoundedFanIn.NativeSumDeletion

private def rotate {p : ℕ} (t x : Fin p) : Fin p :=
  ⟨arcOffset t x,by
    unfold arcOffset
    split <;> have := t.isLt <;> have := x.isLt <;> omega⟩

private theorem rotate_injective {p : ℕ} (t : Fin p) : Function.Injective (rotate t) := by
  intro x y h
  have he := congrArg Fin.val h
  change arcOffset t x = arcOffset t y at he
  apply Fin.ext
  unfold arcOffset at he
  split at he <;> split at he <;> have := x.isLt <;> have := y.isLt <;> omega

private theorem rotate_conf {p q : ℕ} (hq : 0 < q) (t x y : Fin p)
    (h : (fraction p q hq).conf x y) : (fraction p q hq).conf (rotate t x) (rotate t y) := by
  change max x.val y.val - min x.val y.val < q ∨
    p - (max x.val y.val - min x.val y.val) < q at h
  change max (arcOffset t x) (arcOffset t y) - min (arcOffset t x) (arcOffset t y) < q ∨
    p - (max (arcOffset t x) (arcOffset t y) - min (arcOffset t x) (arcOffset t y)) < q
  unfold arcOffset
  have := x.isLt
  have := y.isLt
  split <;> split <;> omega

private theorem zero_clique_card_le {p q : ℕ} (hq : 0 < q) (hp : 2*q ≤ p)
    (z : Fin p) (hz : z.val = 0) (S : Finset (Fin p)) (hzS : z ∈ S)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (fraction p q hq).conf x y) : S.card ≤ q := by
  classical
  have zone (x : S) : x.val.val < q ∨ p - x.val.val < q := by
    have hh := hc z hzS x.val x.property
    change max z.val x.val.val - min z.val x.val.val < q ∨
      p - (max z.val x.val.val - min z.val x.val.val) < q at hh
    simpa [hz] using hh
  let f (x : S) : Fin q :=
    ⟨if x.val.val < q then x.val.val else q - (p - x.val.val),by
      have hh := x.val.isLt
      have hz := zone x
      split <;> omega⟩
  have hf : Function.Injective f := by
    intro x y he
    have hv := congrArg Fin.val he
    have hx := x.val.isLt
    have hy := y.val.isLt
    have hzₓ := zone x
    have hzᵧ := zone y
    change (if x.val.val < q then x.val.val else q-(p-x.val.val)) =
      (if y.val.val < q then y.val.val else q-(p-y.val.val)) at hv
    have hxy := hc x.val x.property y.val y.property
    change max x.val.val y.val.val - min x.val.val y.val.val < q ∨
      p - (max x.val.val y.val.val - min x.val.val y.val.val) < q at hxy
    apply Subtype.ext
    apply Fin.ext
    split at hv <;> split at hv <;> omega
  simpa using Fintype.card_le_of_injective f hf

theorem native_clique_card_le {p q : ℕ} (hq : 0 < q) (hp : 2*q ≤ p)
    (S : Finset (Fin p)) (hc : ∀ x ∈ S, ∀ y ∈ S, (fraction p q hq).conf x y) :
    S.card ≤ q := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨t,ht⟩ := hS
    let S' := S.image (rotate t)
    have hzero : (rotate t t).val = 0 := by simp [rotate,arcOffset]
    have hmem : rotate t t ∈ S' := Finset.mem_image_of_mem _ ht
    have hh : ∀ x ∈ S', ∀ y ∈ S', (fraction p q hq).conf x y := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact rotate_conf hq t a b (hc a ha b hb)
    have hbound := zero_clique_card_le hq hp (rotate t t) hzero S' hmem hh
    simpa [S',Finset.card_image_of_injective _ (rotate_injective t)] using hbound
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he]

theorem native_power_clique_card_le {p q n : ℕ} (hq : 0 < q) (hp : 2*q ≤ p)
    (S : Finset (strong (fun _ : Fin n => fraction p q hq)).Vertex)
    (hc : IsClique (strong (fun _ : Fin n => fraction p q hq)) S) : S.card ≤ q^n := by
  classical
  let T (i : Fin n) : Finset (Fin p) := S.image (fun u => u i)
  let f (x : S) : ∀ i, T i := fun i =>
    ⟨x.val i,Finset.mem_image_of_mem _ x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hbound (i : Fin n) : (T i).card ≤ q := by
    apply native_clique_card_le hq hp
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact hc u hu v hv i
  calc
    S.card ≤ Fintype.card (∀ i, T i) := by simpa using Fintype.card_le_of_injective f hf
    _ = ∏ i, (T i).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _i : Fin n, q := Finset.prod_le_prod fun i _ => hbound i
    _ = _ := by simp

#print axioms native_clique_card_le
#print axioms native_power_clique_card_le

end Emergent.BoundedFanIn.NativeSumDeletion
