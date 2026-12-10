import SomewhereDenseLocal
import DowTreeProof
import Mathlib.Data.List.OfFn

namespace TopologyChallenge.SomewhereDense

open Set Topology

private theorem round_history_succ {R : Type} (p : ℕ → R) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => p i.val) =
      (List.ofFn fun i : Fin n => p i.val) ++ [p n] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

private noncomputable def openRound {X : Type} [TopologicalSpace X]
    (σ : OpenStrategy X) (h : List (Round X)) (x : X) : Round X := by
  classical
  exact ⟨σ h, if hx : x ∈ (σ h).val then ⟨x, hx⟩
    else ⟨(σ h).property.2.some, (σ h).property.2.some_mem⟩⟩

private noncomputable def openHistory {X : Type} [TopologicalSpace X]
    (σ : OpenStrategy X) (l : List X) : List (Round X) :=
  l.foldl (fun h x => h ++ [openRound σ h x]) []

private theorem open_defeat {X : Type} [TopologicalSpace X] [T1Space X] [RegularSpace X]
    [Countable X] (loc : LocallyLacks X) (crowd : BernerJuhasz.Crowded X) (σ : OpenStrategy X) :
    ∃ p : ℕ → Round X, FollowsOpen σ p ∧ ¬ OpenWins p := by
  classical
  let B := range (fun l : List X => (σ (openHistory σ l)).val)
  obtain ⟨D, Do, Dd, Davoid⟩ :=
    dense_open_leaves_choices loc crowd B (countable_range _) (by
      rintro _ ⟨l, rfl⟩
      exact (σ (openHistory σ l)).property)
  have hpick (l : List X) : ((σ (openHistory σ l)).val \ D).Nonempty :=
    Davoid _ (mem_range_self l)
  let pick (l : List X) := (hpick l).some
  let pointsSoFar : ℕ → List X := Nat.rec [] (fun _ l => l ++ [pick l])
  let p (n : ℕ) := openRound σ (openHistory σ (pointsSoFar n)) (pick (pointsSoFar n))
  have hist (n : ℕ) : history p n = openHistory σ (pointsSoFar n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.ofFn fun i : Fin (n + 1) => p i.val) = _
      rw [round_history_succ]
      change history p n ++ [p n] = _
      rw [ih]
      simp [pointsSoFar, openHistory, List.foldl_append, p]
  refine ⟨p, fun n => by rw [hist]; rfl, ?_⟩
  have rangeAvoid : range (fun n => (p n).snd.val) ⊆ Dᶜ := by
    rintro _ ⟨n, rfl⟩
    have h := (hpick (pointsSoFar n)).some_mem
    simpa [p, openRound, h.1, pick] using h.2
  have closureAvoid : closure (range (fun n => (p n).snd.val)) ⊆ Dᶜ :=
    closure_minimal rangeAvoid Do.isClosed_compl
  intro hw
  obtain ⟨x, hxD, hx⟩ := Dd.exists_mem_open isOpen_interior hw
  exact closureAvoid (interior_subset hx) hxD

private theorem point_defeat {X : Type} [TopologicalSpace X] [Nonempty X]
    (defeat : ∀ σ : BernerJuhasz.FirstStrategy X, ∃ p : ℕ → BernerJuhasz.Round X,
      BernerJuhasz.FollowsFirst σ p ∧ BernerJuhasz.SecondWins p) (φ : PointStrategy X) :
    ∃ q : ℕ → Round X, FollowsPoint φ q ∧ OpenWins q := by
  classical
  let replies (h : List (Round X)) (U : OpenOffer X) := (φ h U).val
  have repliesDense (h : List (Round X)) : Dense (range (replies h)) :=
    dense_iff_inter_open.mpr fun U hU hne =>
      ⟨replies h ⟨U, hU, hne⟩, (φ h ⟨U, hU, hne⟩).property, mem_range_self _⟩
  let offer (h : List (Round X)) : BernerJuhasz.DenseMove X := ⟨range (replies h), repliesDense h⟩
  let rep (h : List (Round X)) (x : X) : OpenOffer X :=
    if hx : x ∈ range (replies h) then Classical.choose hx
    else ⟨univ, isOpen_univ, univ_nonempty⟩
  let lift (h : List (Round X)) (x : X) : Round X := ⟨rep h x, φ h (rep h x)⟩
  let sim (l : List (BernerJuhasz.Round X)) : List (Round X) :=
    l.foldl (fun h r => h ++ [lift h r.snd.val]) []
  let σ (h : List (BernerJuhasz.Round X)) : BernerJuhasz.DenseMove X := offer (sim h)
  obtain ⟨p, hp, hd⟩ := defeat σ
  let q (n : ℕ) := lift (sim (BernerJuhasz.history p n)) (p n).snd.val
  have hist (n : ℕ) : history q n = sim (BernerJuhasz.history p n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.ofFn fun i : Fin (n + 1) => q i.val) = _
      rw [round_history_succ]
      change history q n ++ [q n] = _
      rw [ih]
      have hs : BernerJuhasz.history p (n + 1) = BernerJuhasz.history p n ++ [p n] :=
        round_history_succ p n
      rw [hs]
      simp [sim, List.foldl_append, q]
  have qeq (n : ℕ) : (q n).snd.val = (p n).snd.val := by
    have hx : (p n).snd.val ∈ range (replies (sim (BernerJuhasz.history p n))) := by
      have hv : (p n).fst.val = (σ (BernerJuhasz.history p n)).val :=
        congrArg Subtype.val (hp n)
      exact (congrArg (fun D : Set X => (p n).snd.val ∈ D) hv).mp (p n).snd.property
    change replies _ (rep _ _) = _
    rw [show rep (sim (BernerJuhasz.history p n)) (p n).snd.val = Classical.choose hx from dite_eq_left hx]
    exact Classical.choose_spec hx
  refine ⟨q, fun n => by rw [hist], ?_⟩
  unfold OpenWins
  simp only [qeq]
  rw [hd.closure_eq, interior_univ]
  exact univ_nonempty

private theorem alpha_open {X : Type} [TopologicalSpace X] {W : Set X}
    (Wo : IsOpen W) (h : BernerJuhasz.AlphaTwo X) : BernerJuhasz.AlphaTwo W := by
  classical
  let i : W → X := Subtype.val
  have ii : Function.Injective i := Subtype.val_injective
  intro x S hS
  have hs (n : ℕ) : (i '' S n).Infinite ∧ BernerJuhasz.ConvergesAsSet (i '' S n) x.val := by
    refine ⟨(hS n).1.image ii.injOn, ?_⟩
    intro U Uo hx
    apply ((hS n).2 (i ⁻¹' U) (Uo.preimage continuous_subtype_val) hx).image i |>.subset
    rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
    exact ⟨y, ⟨hy, hn⟩, rfl⟩
  obtain ⟨A, Ac, Ainf⟩ := h x.val (fun n => i '' S n) hs
  refine ⟨i ⁻¹' A, ?_, ?_⟩
  · intro U Uo hx
    have openImage : IsOpen (i '' U) := Wo.isOpenEmbedding_subtypeVal.isOpenMap _ Uo
    have hfinite := (Ac _ openImage (mem_image_of_mem _ hx)).preimage ii.injOn
    apply hfinite.subset
    intro y hy
    exact ⟨hy.1, fun ⟨z, hz, hzy⟩ => hy.2 (ii hzy ▸ hz)⟩
  · intro n hfin
    apply Ainf n
    apply (hfin.image i).subset
    rintro _ ⟨ha, y, hy, rfl⟩
    exact ⟨y, ⟨ha, hy⟩, rfl⟩

theorem result : statement := by
  obtain ⟨ι, _, ⟨scale⟩⟩ := BernerJuhasz.boundingScale
  let τ := BernerJuhasz.refined (BernerJuhasz.DowTree.base scale) BernerJuhasz.DowTree.cone
  let : TopologicalSpace BernerJuhasz.DowTree.Node := τ
  obtain ⟨ht1, hr, hf, ha, hc, hl⟩ := BernerJuhasz.DowTree.dowTree scale
  obtain ⟨W, Wo, ⟨w, hw⟩, localW⟩ := exists_localCore hl
  let : Nonempty W := ⟨⟨w, hw⟩⟩
  have crowd : BernerJuhasz.Crowded W := by
    intro x xopen
    apply hc x.val
    simpa using Wo.isOpenEmbedding_subtypeVal.isOpenMap _ xopen
  have aw := alpha_open Wo ha
  have de := BernerJuhasz.firstDefeat W (BernerJuhasz.denseConvergentSetsOfFrechet W crowd) aw
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
    open_defeat localW crowd, point_defeat de⟩

#print axioms result

end TopologyChallenge.SomewhereDense
