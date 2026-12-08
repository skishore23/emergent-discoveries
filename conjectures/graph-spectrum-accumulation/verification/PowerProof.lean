import PowerSpec
import ConeProof
import FiniteCover

namespace SpectralAccumulation

open SimpleGraph

theorem powerGluing : powerStatement := by
  intro V G a b r n m hab cuts covered
  classical
  choose tag keeps using covered
  let image (w : Fin n → ConeVertex V r) (i : Fin n) :=
    cutMap a b (cuts (tag w) i).val (w i)
  refine ⟨fun w => (tag w, image w), ?_⟩
  intro u v distinct separated
  by_cases same : tag u = tag v
  · have witness : ∃ i, ((cone Gᶜ r)ᶜ)ᶜ.Adj (u i) (v i) := by
      by_contra noWitness
      apply separated
      refine ⟨distinct, fun i => ?_⟩
      by_cases eq : u i = v i
      · exact Or.inl eq
      · exact Or.inr (by
          by_contra notAdj
          exact noWitness ⟨i, ⟨eq, notAdj⟩⟩)
    obtain ⟨i, hi⟩ := witness
    rw [compl_compl] at hi
    have distinguish := cutPreserves V Gᶜ a b r (cuts (tag u) i).val hab
      (Nat.le_of_lt_succ (cuts (tag u) i).isLt) (u i) (v i)
      (keeps u i) (same.symm ▸ keeps v i) hi
    have lift : Gᶜ.Adj (image u i) (image v i) := by
      simpa only [image, same] using distinguish
    refine ⟨fun eq => lift.1 (congrFun (congrArg Prod.snd eq) i), fun adj => ?_⟩
    rcases adj.2.2 with eq | inPower
    · exact lift.1 (congrFun eq i)
    · rcases inPower.2 i with eq | gAdj
      · exact lift.1 eq
      · exact lift.2 gAdj
  · refine ⟨fun eq => same (congrArg Prod.fst eq), fun adj => ?_⟩
    exact adj.2.1.elim same (fun impossible => impossible)

private def bandIndex {V : Type} {r : ℕ} (v : ConeVertex V r) : Fin (r + 1) :=
  ⟨Band v, by
    cases v with
    | none => exact Nat.lt_succ_self r
    | some p => exact Nat.lt_trans p.2.isLt (Nat.lt_succ_self r)⟩

private theorem bandWordCount {r n : ℕ} (w : Fin n → Fin (r + 1)) :
    Fintype.card {c : Fin n → Fin (r + 1) // ∀ i, c i ≠ w i} = r ^ n := by
  let Part (i : Fin n) := {k : Fin (r + 1) // k ≠ w i}
  let equiv : {c : Fin n → Fin (r + 1) // ∀ i, c i ≠ w i} ≃ (∀ i, Part i) :=
    ⟨fun c i => ⟨c.val i, c.property i⟩, fun c => ⟨fun i => (c i).val, fun i => (c i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr equiv, Fintype.card_pi]
  have each (i : Fin n) : Fintype.card (Part i) = r := by
    exact (Fintype.card_subtype_compl fun k : Fin (r + 1) => k = w i).trans (by simp)
  simp only [each, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem countedPowerGluing : countedPowerStatement := by
  intro V G a b r n m hab bound
  let Word := Fin n → Fin (r + 1)
  let keeps (w c : Word) : Prop := ∀ i, c i ≠ w i
  letI (u c : Word) : Decidable (keeps u c) := inferInstanceAs (Decidable (∀ i, c i ≠ u i))
  have count (w : Word) :
      Fintype.card {c : Word // ¬ keeps w c} = (r + 1) ^ n - r ^ n := by
    rw [Fintype.card_subtype_compl, bandWordCount w]
    simp [Word]
  have covered := cover_of_counts keeps m ((r + 1) ^ n - r ^ n) count (by simpa [Word] using bound)
  obtain ⟨cuts, hc⟩ := covered
  apply powerGluing V G a b r n m hab cuts
  intro w
  obtain ⟨j, hj⟩ := hc (fun i => bandIndex (w i))
  refine ⟨j, fun i eq => ?_⟩
  exact hj i (Fin.ext eq.symm)

end SpectralAccumulation

#print axioms SpectralAccumulation.powerGluing
#print axioms SpectralAccumulation.countedPowerGluing
