import Publication.SymmetricParityFiber.Spec

namespace Emergent.SymmetricRank

abbrev DiagonalBits (m : ℕ) := Fin m → ZMod 2
abbrev OffBits (m : ℕ) := OffDiagonal m → ZMod 2
abbrev FiberBits (m : ℕ) := DiagonalBits m × OffBits m

def diagSlot {m : ℕ} (i : Fin m) : Upper m := ⟨(i,i), le_rfl⟩
def offSlot {m : ℕ} (e : OffDiagonal m) : Upper m := ⟨e.val, e.property.le⟩

def splitNative (m : ℕ) : Vertex m ≃ FiberBits m where
  toFun v := (fun i => v (diagSlot i), fun e => v (offSlot e))
  invFun p e := if h : e.val.1 < e.val.2 then p.2 ⟨e.val,h⟩ else p.1 e.val.1
  left_inv v := by
    funext e
    by_cases h : e.val.1 < e.val.2
    · simp only [dite_eq_left h]
      congr
    · simp only [dite_eq_right h]
      congr 1
      apply Subtype.ext
      have he : e.val.2 = e.val.1 := le_antisymm (le_of_not_gt h) e.property
      exact Prod.ext rfl he.symm
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [diagSlot]
    · funext e
      simp [offSlot,e.property]

def quadraticBits {m : ℕ} (a : DiagonalBits m) : OffBits m :=
  fun e => a e.val.1 * a e.val.2

def polarizedBits {m : ℕ} (a b : DiagonalBits m) : OffBits m :=
  fun e => a e.val.1 * b e.val.2 + a e.val.2 * b e.val.1

theorem quadraticBits_add {m : ℕ} (a b : DiagonalBits m) :
    quadraticBits (a+b) = quadraticBits a + quadraticBits b + polarizedBits a b := by
  funext e
  simp only [quadraticBits,polarizedBits,Pi.add_apply]
  ring

private theorem bit_sq (b : ZMod 2) : b*b = b := by
  fin_cases b <;> rfl

theorem binary_add_self (b : ZMod 2) : b+b = 0 := by
  fin_cases b <;> decide

private theorem add_cancel_bit (a b : ZMod 2) : a+b+b = a := by
  rw [add_assoc,binary_add_self,add_zero]

/-- Within each diagonal fiber change the off-diagonal origin by its quadratic bit vector. -/
def quadraticRelabel (m : ℕ) : FiberBits m ≃ FiberBits m where
  toFun p := (p.1,p.2+quadraticBits p.1)
  invFun p := (p.1,p.2+quadraticBits p.1)
  left_inv p := Prod.ext rfl (funext fun e => add_cancel_bit (p.2 e) (quadraticBits p.1 e))
  right_inv p := Prod.ext rfl (funext fun e => add_cancel_bit (p.2 e) (quadraticBits p.1 e))

def nativeFiberEquiv (m : ℕ) : Vertex m ≃ FiberBits m :=
  (splitNative m).trans (quadraticRelabel m)

noncomputable def polarizedTranslation (m : ℕ) :
    Matrix (FiberBits m) (FiberBits m) (ZMod 2) := by
  classical
  exact fun r c => if r.2 = c.2 + polarizedBits r.1 c.1 then 1 else 0

theorem fiber_translation_condition {m : ℕ} (r c : FiberBits m) (x : DiagonalBits m) :
    (nativeFiberEquiv m).symm r = (nativeFiberEquiv m).symm c + rankOne x ↔
      x = r.1+c.1 ∧ r.2 = c.2 + polarizedBits r.1 c.1 := by
  constructor
  · intro h
    have hdiag (i : Fin m) : r.1 i = c.1 i + x i := by
      have hh := congrFun h (diagSlot i)
      simpa [nativeFiberEquiv,quadraticRelabel,splitNative,diagSlot,rankOne,bit_sq] using hh
    have hx : x = r.1+c.1 := by
      funext i
      change x i = r.1 i+c.1 i
      rw [hdiag,add_comm (c.1 i) (x i),add_cancel_bit]
    refine ⟨hx,?_⟩
    funext e
    have hh := congrFun h (offSlot e)
    rw [hx] at hh
    have hq : r.2 e + quadraticBits r.1 e =
        c.2 e + quadraticBits c.1 e + quadraticBits (r.1+c.1) e := by
      simpa [nativeFiberEquiv,quadraticRelabel,splitNative,offSlot,e.property,rankOne,
        quadraticBits] using hh
    rw [quadraticBits_add] at hq
    change r.2 e = c.2 e + polarizedBits r.1 c.1 e
    calc
      r.2 e = (r.2 e + quadraticBits r.1 e) + quadraticBits r.1 e :=
        (add_cancel_bit _ _).symm
      _ = c.2 e + polarizedBits r.1 c.1 e +
          (quadraticBits r.1 e + quadraticBits r.1 e) +
          (quadraticBits c.1 e + quadraticBits c.1 e) := by
        rw [hq]
        simp only [Pi.add_apply]
        abel
      _ = _ := by rw [binary_add_self,binary_add_self,add_zero,add_zero]
  · rintro ⟨rfl,h⟩
    apply (splitNative m).injective
    apply Prod.ext
    · funext i
      simp [nativeFiberEquiv,quadraticRelabel,splitNative,diagSlot,rankOne,bit_sq,
        add_left_comm, binary_add_self]
    · funext e
      have he := congrFun h e
      simp only [Pi.add_apply] at he
      have hq : r.2 e + quadraticBits r.1 e =
          c.2 e + quadraticBits c.1 e + quadraticBits (r.1+c.1) e := by
        rw [he, quadraticBits_add]
        simp only [Pi.add_apply]
        rw [show c.2 e + quadraticBits c.1 e +
            (quadraticBits r.1 e + quadraticBits c.1 e + polarizedBits r.1 c.1 e) =
            (c.2 e + polarizedBits r.1 c.1 e) + quadraticBits r.1 e +
            (quadraticBits c.1 e + quadraticBits c.1 e) by abel]
        rw [binary_add_self,add_zero]
      simpa [nativeFiberEquiv,quadraticRelabel,splitNative,offSlot,e.property,rankOne,
        quadraticBits] using hq

theorem native_reindex_polarized (m : ℕ) :
    Matrix.reindex (nativeFiberEquiv m) (nativeFiberEquiv m) (nativeParity m) =
      polarizedTranslation m := by
  classical
  ext r c
  change (∑ x : DiagonalBits m, if (nativeFiberEquiv m).symm r =
    (nativeFiberEquiv m).symm c + rankOne x then (1 : ZMod 2) else 0) = _
  simp only [fiber_translation_condition,polarizedTranslation,
    ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem native_rank_polarized (m : ℕ) :
    (nativeParity m).rank = (polarizedTranslation m).rank := by
  rw [← native_reindex_polarized, Matrix.rank_reindex]

#print axioms native_rank_polarized

end Emergent.SymmetricRank
