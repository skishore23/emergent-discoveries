import Publication.StructuralRounding.Spec
import Publication.StructuralRounding.Source.Methods43Native
import Publication.StructuralRounding.Source.Methods45Transport

namespace StructuralRounding

open scoped BigOperators

private abbrev originalAttachments {l k r : ℕ} (A : Attachments l k r) :
    Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain.Attachments l k r :=
  ⟨A.enter, A.exitTo, A.intoHinge, A.outOfHinge⟩

open Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
open Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition.ThirdsChain
  (rational_chain_four_thirds typed_product_law typed_product_literal_law native_chain_cover_transport)

private theorem walk_agreement {V : Type} {r : V → V → Prop} {keep : V → Prop} {x y : V} :
    Walk r keep x y ↔
      Emergent.StructuralMethods.VertexCoverTransfer.MiddleBoundary.Walk r keep x y := by
  constructor
  · intro h
    induction h with
    | refl x kept => exact .refl x kept
    | step kept arc _ ih => exact .step kept arc ih
  · intro h
    induction h with
    | refl x kept => exact .refl x kept
    | step kept arc _ ih => exact .step kept arc ih

private theorem requests_agreement {n : ℕ} (G : FourArcs n) (D : Finset (Fin n)) :
    ThreeRequests G D ↔ SeparatedMarks.ThreeRequests G D := by
  simp only [ThreeRequests, SeparatedMarks.ThreeRequests, LinearResidual.RetainedReach,
    walk_agreement]
  rfl

private theorem distribution_agreement {n : ℕ} (G : FourArcs n) (x : Fin n → ℚ) :
    RationalCutDistribution G x ↔ ThirdsChain.RationalCutDistribution G x := by
  simp only [RationalCutDistribution, ThirdsChain.RationalCutDistribution, requests_agreement]

private theorem triple_agreement {l k r n : ℕ} (A : Attachments l k r)
    (enc : ChainCore l k r ≃ Fin n) (S : Finset (Fin n)) :
    Triple A enc S ↔ ThirdsChain.Triple (originalAttachments A) enc S := by
  constructor <;> intro h <;> cases h with
  | lr x p y a b => exact .lr x p y a b
  | lh x p h a b => exact .lh x p h a b
  | hr h p y a b => exact .hr h p y a b

private theorem rounding : RationalChainFourThirds := by
  intro l k r n A enc hf x hx
  exact (distribution_agreement _ _).mpr
    (rational_chain_four_thirds l k r n (originalAttachments A) enc hf x hx)

private theorem products : TypedProductLaw := by
  intro l k r n A enc
  obtain ⟨cuts, fractional, repair⟩ := typed_product_law l k r n (originalAttachments A) enc
  refine ⟨?_, ?_, ?_⟩
  · intro D
    rw [requests_agreement]
    simp only [triple_agreement]
    exact cuts D
  · intro x
    simp only [triple_agreement]
    exact fractional x
  · intro x hx
    exact (distribution_agreement _ _).mpr (repair x hx)

private theorem literal_products : LiteralProductTransport := by
  intro l k r n A enc p h
  obtain ⟨N, e, w, q, _, _, guard, _, _, prices, aux_prices, actions, below, budgets, _, fraction⟩ :=
    typed_product_literal_law l k r n (originalAttachments A) enc p h
  let s := e (.inl (SeparatedMarks.baseTerminal n 0))
  let t := e (.inl (SeparatedMarks.baseTerminal n 3))
  let u := e (.inl (SeparatedMarks.leftPort n))
  let a := e (.inl (SeparatedMarks.baseTerminal n 1))
  let b := e (.inl (SeparatedMarks.baseTerminal n 2))
  let z := e (.inl (SeparatedMarks.rightPort n))
  let c := SeparatedMarks.core e
  let price := fun i => SeparatedMarks.nativePrice p (e.symm i)
  exact ⟨N,w,q,s,t,u,a,b,z,c,price,guard,prices,aux_prices,
    by simp only [requests_agreement]; exact actions,
    by simp only [requests_agreement]; exact below,
    by simp only [requests_agreement]; exact budgets,
    fraction⟩

private abbrev originalIncidence {l h r : ℕ} (E : TripartiteIncidence l h r) :
    ThirdsChain.TripartiteIncidence l h r := ⟨E.lh, E.hr, E.lr⟩

private theorem literal_cover : LiteralCoverTransport := by
  intro l h r E w hn
  let n := Fintype.card (ChainCore l (2*h+l) r)
  let enc := Fintype.equivFin (ChainCore l (2*h+l) r)
  obtain ⟨e, words, q, f, _, _, _, guard, _, _, prices, nonneg, positive, aux, cuts, lift, budget⟩ :=
    native_chain_cover_transport l h r n (originalIncidence E) enc w hn
  let s := e (.inl (SeparatedMarks.baseTerminal n 0))
  let t := e (.inl (SeparatedMarks.baseTerminal n 3))
  let u := e (.inl (SeparatedMarks.leftPort n))
  let a := e (.inl (SeparatedMarks.baseTerminal n 1))
  let b := e (.inl (SeparatedMarks.baseTerminal n 2))
  let z := e (.inl (SeparatedMarks.rightPort n))
  let price := fun i => SeparatedMarks.nativePrice
    (fun x => ThirdsChain.coverPrice w (enc.symm x)) (e.symm i)
  exact ⟨words,q,s,t,u,a,b,z,f,price,guard,prices,nonneg,positive,aux,cuts,lift,budget⟩

theorem result : statement :=
  ⟨rounding, products, literal_products, literal_cover⟩

#print axioms result

end StructuralRounding
