import Publication.StructuralRounding.Source.Methods27Paths
import Publication.StructuralRounding.Source.Methods27Price

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open MiddleBoundary
open Mixed

variable {N d : ℕ} {w : Fin N → Word d} {q : Word d} {s t : Fin N}

abbrev Mark (P : SimplePath (projected w) s t) (i : Fin P.length) :=
  directedGap 3 w (P.vertex i.castSucc) (P.vertex i.succ)

theorem gap_exclusive {u v : Fin N} (h : directedGap 2 w u v) (hg : directedGap 3 w u v) :
    False := by
  have he := h.2.symm.trans hg.2
  omega

theorem path_forces_two (g : literalGuard w q s t) {S : Finset (Fin N)}
    (P : SimplePath (projected w) s t) (keep : ∀ i, P.vertex i ∈ S)
    (f : ∃ f, repaired w q f ∧ keptOn S f) :
    ∃ i j : Fin P.length, i < j ∧ Mark P i ∧ Mark P j := by
  classical
  by_contra hn
  let T (k : ℕ) := ∀ j : Fin P.length, j.val < k → ¬ Mark P j
  let b (k : ℕ) : Bool := if T k then true else false
  let node (k : Fin (P.length+1)) : Node N := (P.vertex k,b k.val)
  have edge (i : Fin P.length) : Arc w (node i.castSucc) (node i.succ) := by
    rcases P.step i with ho | hc
    · have hh : T i.val ↔ T (i.val+1) := by
        constructor
        · intro h j hj
          by_cases he : j.val = i.val
          · have ej : j = i := Fin.ext he
            subst j
            exact gap_exclusive ho
          · exact h j (by omega)
        · intro h j hj
          exact h j (by omega)
      have hb : b i.val = b (i.val+1) := by
        by_cases h : T i.val
        · simp only [b,ite_eq_left h,ite_eq_left (hh.mp h)]
        · simp only [b,ite_eq_right h,ite_eq_right (fun h' => h (hh.mpr h'))]
      change Arc w (P.vertex i.castSucc,b i.val) (P.vertex i.succ,b (i.val+1))
      rw [← hb]
      exact .ordered _ _ _ ho
    · have ht : T i.val := fun j hj hm => hn ⟨j,i,hj,hm,hc⟩
      have hf : ¬ T (i.val+1) := fun hh => hh i (by omega) hc
      change Arc w (P.vertex i.castSucc,b i.val) (P.vertex i.succ,b (i.val+1))
      simp only [b,ite_eq_left ht,ite_eq_right hf]
      exact .crossed _ _ hc
  have walk (k : ℕ) (hk : k ≤ P.length) :
      Walk (Arc w) (Retained S) (node 0) (node ⟨k,by omega⟩) := by
    induction k with
    | zero => exact .refl _ (keep 0)
    | succ k ih =>
      let i : Fin P.length := ⟨k,by omega⟩
      exact (ih (by omega)).snoc (edge i) (keep i.succ)
  have ht : ForceTrue w q (node 0) := by
    intro a ha
    change apart (shift (w (P.vertex 0)) a) q at ha
    rw [P.first] at ha
    rw [g.2.2.2.1 a |>.mp ha]
    exact bit_top _
  have hf : ForceFalse w q (node (Fin.last P.length)) := by
    intro a ha
    change apart (shift (w (P.vertex (Fin.last P.length))) a) q at ha
    rw [P.last] at ha
    rw [g.2.2.2.2.1 a |>.mp ha]
    exact bit_bottom _
  exact conflict_impossible (walk P.length le_rfl) ht hf f

def bands (i j k : ℕ) : Fin 3 := if k ≤ i then 2 else if k ≤ j then 1 else 0

theorem bands_back {i j a b : ℕ} (h : b ≤ a) : bands i j a ≤ bands i j b := by
  by_cases hb : b ≤ i
  · simp only [bands,ite_eq_left hb]
    exact (by decide : ∀ x : Fin 3, x ≤ 2) _
  · have ha : ¬ a ≤ i := by omega
    simp only [bands,ite_eq_right hb,ite_eq_right ha]
    by_cases hc : b ≤ j
    · simp only [ite_eq_left hc]
      split
      · exact le_rfl
      · decide
    · simp [hc,show ¬ a ≤ j by omega]

theorem bands_step {i j a : ℕ} (hi : a ≠ i) (hj : a ≠ j) :
    bands i j a = bands i j (a+1) := by
  unfold bands
  by_cases ha : a ≤ i
  · simp [ha,show a+1 ≤ i by omega]
  · simp only [ite_eq_right ha,ite_eq_right (show ¬ a+1 ≤ i by omega)]
    by_cases hb : a ≤ j
    · simp [hb,show a+1 ≤ j by omega]
    · simp [hb,show ¬ a+1 ≤ j by omega]

theorem bands_cross {i j a b : ℕ} (h : i < j) (hab : b ≤ a+1) :
    ¬ (bands i j a = 2 ∧ bands i j b = 0) := by
  rintro ⟨ha,hb⟩
  have hai : a ≤ i := by
    by_contra hn
    simp only [bands,ite_eq_right hn] at ha
    split at ha <;> contradiction
  have hbj : j < b := by
    by_contra hn
    have he : b ≤ j := by omega
    simp only [bands,ite_eq_left he] at hb
    split at hb <;> contradiction
  omega

theorem marked_repair (g : literalGuard w q s t)
    (P : SimplePath (projected w) s t) (short : ShortcutFree P)
    (i j : Fin P.length) (hij : i < j) (hi : Mark P i) (hj : Mark P j) :
    ∃ f, repaired w q f ∧ keptOn (Finset.univ.map P.vertex) f := by
  classical
  let S := Finset.univ.map P.vertex
  let phase (a : Fin (P.length+1)) := bands i.val j.val a.val
  have phaseS : phase 0 = 2 := by simp [phase,bands]
  have phaseT : phase (Fin.last P.length) = 0 := by
    have hh : i.val < P.length := i.isLt
    have hh' : j.val < P.length := j.isLt
    simp [phase,bands,show ¬ P.length ≤ i.val by omega,show ¬ P.length ≤ j.val by omega]
  have passOrder (a b : Fin (P.length+1))
      (h : directedGap 2 w (P.vertex a) (P.vertex b)) : phase a ≤ phase b := by
    by_cases hb : b.val ≤ a.val
    · exact bands_back hb
    have hn : ¬ a.val+1 < b.val := fun hc => short a b hc (.inl h)
    have hab : a.val+1 = b.val := by omega
    have notMark (r : Fin P.length) (hr : Mark P r) : a.val ≠ r.val := by
      intro he
      have ha : r.castSucc = a := Fin.ext he.symm
      have hb' : r.succ = b := Fin.ext (by simpa [← he] using hab)
      change directedGap 3 w (P.vertex r.castSucc) (P.vertex r.succ) at hr
      rw [ha,hb'] at hr
      exact gap_exclusive h hr
    have ph := bands_step (notMark i hi) (notMark j hj)
    exact le_of_eq (ph.trans (congrArg (bands i.val j.val) hab))
  have passCross (a b : Fin (P.length+1))
      (h : directedGap 3 w (P.vertex a) (P.vertex b)) :
      ¬ (phase a = 2 ∧ phase b = 0) :=
    bands_cross hij (Nat.le_of_not_gt (fun hc => short a b hc (.inr h)))
  let Good (x : Node N) := ∀ a, P.vertex a = x.1 → bit (phase a) x.2
  have propagate (x y : Node N) (hx : Retained S x) (_hy : Retained S y)
      (arc : Arc w x y) (good : Good x) : Good y := by
    cases arc with
    | down u => exact fun a ha => bit_down _ (good a ha)
    | ordered u v b h =>
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hx
      intro z hz
      exact (bit_order _ _).mp (passOrder a z (by simpa [ha,hz] using h)) b (good a ha)
    | crossed u v h =>
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hx
      intro z hz
      exact (bit_cross _ _).mp (passCross a z (by simpa [ha,hz] using h)) (good a ha)
  have legal (a : Fin (P.length+1)) : apart (shift (w (P.vertex a)) (phase a)) q := by
    by_cases hs : P.vertex a = s
    · have he : a = 0 := P.vertex.injective (hs.trans P.first.symm)
      rw [he,P.first,phaseS,g.2.2.2.1]
    · by_cases ht : P.vertex a = t
      · have he : a = Fin.last P.length := P.vertex.injective (ht.trans P.last.symm)
        rw [he,P.last,phaseT,g.2.2.2.2.1]
      · exact g.2.2.2.2.2 _ hs ht _
  apply repair_from_no_conflict g.2.1
  intro x y hw hx hy
  have start : Good x := fun a ha => hx (phase a) (ha ▸ legal a)
  have finish := hw.propagate (P := Good) propagate start
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hw.last
  exact hy (phase a) (ha ▸ legal a) (finish a ha)

theorem collapse_shortcut (g : literalGuard w q s t) :
    CollapseFailure w q s t ↔ ShortcutCertificate w s t := by
  constructor
  · rintro ⟨S,_,_,⟨P,hP⟩,hf⟩
    let Q : Chain (projected w) (fun x => x ∈ S) s t P.length :=
      ⟨P.vertex,P.first,P.last,P.step,hP⟩
    obtain ⟨m,R,inj,sh⟩ := Q.shortest
    let R' : SimplePath (projected w) s t :=
      ⟨m,⟨R.vertex,inj⟩,R.first,R.last,R.step⟩
    exact ⟨R',sh,path_forces_two g R' R.kept hf⟩
  · rintro ⟨P,short,i,j,hij,hi,hj⟩
    have mem (a) : P.vertex a ∈ Finset.univ.map P.vertex :=
      Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    exact ⟨_,Finset.mem_map.mpr ⟨0,Finset.mem_univ _,P.first⟩,Finset.mem_map.mpr ⟨Fin.last P.length,Finset.mem_univ _,P.last⟩,
      ⟨P,mem⟩,marked_repair g P short i j hij hi hj⟩

theorem native_collapse_certificates : NativeCollapseCertificates :=
  fun _ _ _ _ _ _ g => ⟨collapse_shortcut g,collapse_price⟩

#print axioms native_collapse_certificates
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
