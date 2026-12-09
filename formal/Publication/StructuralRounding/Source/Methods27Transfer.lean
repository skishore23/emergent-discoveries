import Publication.StructuralRounding.Source.Methods27Realization

namespace Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition

open Mixed

structure TokenPath {n : ℕ} (A : Token n → Token n → Prop) (s t : Token n) where
  length : ℕ
  vertex : Fin (length+1) ↪ Token n
  first : vertex 0 = s
  last : vertex (Fin.last length) = t
  step : ∀ i : Fin length, A (vertex i.castSucc) (vertex i.succ)

def TokenShortcutFree {n : ℕ} {A : Token n → Token n → Prop} {s t : Token n}
    (P : TokenPath A s t) : Prop :=
  ∀ i j : Fin (P.length+1), i.val+1 < j.val → ¬ A (P.vertex i) (P.vertex j)

def MarkedHostPath {n : ℕ} (A : Fin n → Fin n → Prop) (a b c e : Fin n) : Prop :=
  ∃ P : TokenPath (host A b c e) (old a) (sink n), TokenShortcutFree P ∧
    ∃ i j : Fin P.length, i < j ∧
      markedHost b (P.vertex i.castSucc) (P.vertex i.succ) ∧
      markedHost b (P.vertex j.castSucc) (P.vertex j.succ)

def HostPathTransport : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Prop) (a b c e : Fin n),
    ([a,b,c,e] : List (Fin n)).Nodup →
    (DisjointPaths A a b c e ↔ MarkedHostPath A a b c e)

variable {n N d : ℕ} {w : Fin N → Word d} {A : Fin n → Fin n → Prop}
variable {a b c e : Fin n} (enc : Token n ≃ Fin N)

theorem host_native_paths
    (harc : ∀ x y, projected w (enc x) (enc y) ↔ host A b c e x y)
    (hmark : ∀ x y, directedGap 3 w (enc x) (enc y) ↔ markedHost b x y) :
    MarkedHostPath A a b c e ↔ ShortcutCertificate w (enc (old a)) (enc (sink n)) := by
  constructor
  · rintro ⟨P,hs,i,j,hij,hi,hj⟩
    let Q : SimplePath (projected w) (enc (old a)) (enc (sink n)) :=
      ⟨P.length,P.vertex.trans enc.toEmbedding,
        congrArg enc P.first,congrArg enc P.last,
        fun k => (harc _ _).mpr (P.step k)⟩
    exact ⟨Q,fun u v huv h => hs u v huv ((harc _ _).mp h),i,j,hij,
      (hmark _ _).mpr hi,(hmark _ _).mpr hj⟩
  · rintro ⟨Q,hs,i,j,hij,hi,hj⟩
    have arc (x y : Fin N) : host A b c e (enc.symm x) (enc.symm y) ↔ projected w x y := by
      simpa only [Equiv.apply_symm_apply] using (harc (enc.symm x) (enc.symm y)).symm
    have mark (x y : Fin N) :
        markedHost b (enc.symm x) (enc.symm y) ↔ directedGap 3 w x y := by
      simpa only [Equiv.apply_symm_apply] using (hmark (enc.symm x) (enc.symm y)).symm
    let P : TokenPath (host A b c e) (old a) (sink n) :=
      ⟨Q.length,Q.vertex.trans enc.symm.toEmbedding,
        by simpa using congrArg enc.symm Q.first,
        by simpa using congrArg enc.symm Q.last,
        fun k => (arc _ _).mpr (Q.step k)⟩
    exact ⟨P,fun u v huv h => hs u v huv ((arc _ _).mp h),i,j,hij,
      (mark _ _).mpr hi,(mark _ _).mpr hj⟩

theorem reduction_of_host_transport (transport : HostPathTransport) :
    NativeDisjointPathsReduction := by
  intro n A a b c e distinct
  obtain ⟨enc,w,q,guard,ax,q0,q1,ex,qp,wp,arc,mark⟩ := realize_host n A a b c e
  exact ⟨enc,w,q,guard,ax,q0,q1,ex,qp,wp,mark,
    (transport n A a b c e distinct).trans
      ((host_native_paths enc arc mark).trans (collapse_shortcut guard).symm)⟩

theorem shortcut_of_local_uniqueness {V : Type} {A : V → V → Prop}
    {n : ℕ} {s t : V} (P : Chain A (fun _ => True) s t n)
    (inj : Function.Injective P.vertex)
    (unique : ∀ x y, A x y →
      (∀ z, A x z → z = y) ∨ (∀ z, A z y → z = x)) :
    ∀ i j : Fin (n+1), i.val+1 < j.val → ¬ A (P.vertex i) (P.vertex j) := by
  intro i j hlt h
  rcases unique _ _ h with ho | hi
  · let k : Fin n := ⟨i.val,by omega⟩
    have hki : k.castSucc = i := Fin.ext rfl
    have hstep := P.step k
    rw [hki] at hstep
    have hk := congrArg Fin.val (inj (ho _ hstep))
    change i.val+1 = j.val at hk
    omega
  · let k : Fin n := ⟨j.val-1,by omega⟩
    have hkj : k.succ = j := Fin.ext (by change j.val-1+1 = j.val; omega)
    have hstep := P.step k
    rw [hkj] at hstep
    have hk := congrArg Fin.val (inj (hi _ hstep))
    change j.val-1 = i.val at hk
    omega

#print axioms host_native_paths
#print axioms reduction_of_host_transport
#print axioms shortcut_of_local_uniqueness
end Emergent.StructuralMethods.VertexCoverTransfer.CollapseRecognition
