module

public import Publication.ChronologicalReplaySpec
public import Publication.ChronologicalReplay.FaceCount

@[expose] public section

open scoped BigOperators
open Finset
namespace ChronologicalReplay.Order

def InHull (V : Fin 3 → Point) (p : Point) : Prop :=
  ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∑ i, w i*(V i).1) = p.1 ∧ (∑ i, w i*(V i).2) = p.2

private def Doubles (V : Fin 3 → Point) (height : ℝ) : Prop :=
  ∃ i j, (V i).1 ≠ (V j).1 ∧ (V i).2 = height ∧ (V j).2 = height

private theorem hull_mono (V W : Fin 3 → Point) (p : Point)
    (h : InHull V p) (step : ∀ i, InHull W (V i)) : InHull W p := by
  classical
  rcases h with ⟨w,wn,wt,wx,wy⟩
  choose v vn vt vx vy using step
  refine ⟨fun j => ∑ i, w i*v i j, fun j => sum_nonneg (fun i _ => mul_nonneg (wn i) (vn i j)),
    ?_, ?_, ?_⟩
  · rw [sum_comm]
    simp_rw [← mul_sum, vt, mul_one]
    exact wt
  · simp only [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum, vx]
    exact wx
  · simp only [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum, vy]
    exact wy

private theorem two_top (V : Fin 3 → Point) (sq : ∀ i, inSquare (V i)) (p q : Point)
    (hp : InHull V p) (hq : InHull V q) (pt : p.2 = 1) (qt : q.2 = 1)
    (hne : p.1 ≠ q.1) : ∃ i j, i ≠ j ∧ (V i).2 = 1 ∧ (V j).2 = 1 := by
  obtain ⟨w,wn,wt,wx,wy⟩ := hp
  obtain ⟨v,vn,vt,vx,vy⟩ := hq
  exact face_needs_two (fun i => (V i).1) (fun i => (V i).2) w v
    (fun i => (sq i).2.2.2) wn vn wt vt (wy.trans pt) (vy.trans qt)
    (by rw [wx,vx]; exact hne)

private theorem two_bottom (V : Fin 3 → Point) (sq : ∀ i, inSquare (V i)) (p q : Point)
    (hp : InHull V p) (hq : InHull V q) (pt : p.2 = -1) (qt : q.2 = -1)
    (hne : p.1 ≠ q.1) : ∃ i j, i ≠ j ∧ (V i).2 = -1 ∧ (V j).2 = -1 := by
  obtain ⟨w,wn,wt,wx,wy⟩ := hp
  obtain ⟨v,vn,vt,vx,vy⟩ := hq
  have transform (u : Fin 3 → ℝ) (h : (∑ i, u i*(V i).2) = -1) :
      (∑ i, u i*(-(V i).2)) = 1 := by
    simp_rw [mul_neg, sum_neg_distrib]
    rw [h]
    norm_num
  obtain ⟨i,j,ij,hi,hj⟩ := face_needs_two (fun i => (V i).1) (fun i => -(V i).2) w v
    (fun i => by have e := (sq i).2.2.1; linarith) wn vn wt vt
    (transform w (wy.trans pt)) (transform v (vy.trans qt)) (by rw [wx,vx]; exact hne)
  exact ⟨i,j,ij,by linarith,by linarith⟩

/-- With at most one slot on an exposed face, a prescribed face point
fixes both coordinates of its unique slot. -/
private theorem singleton_exposed (V : Fin 3 → Point) (p : Point) (sgn : ℝ)
    (sg : sgn = 1 ∨ sgn = -1) (h : InHull V p)
    (support : ∀ i, sgn*(V i).2 ≤ 1) (atFace : sgn*p.2 = 1)
    (single : ∀ i j, sgn*(V i).2 = 1 → sgn*(V j).2 = 1 → (V i).1 = (V j).1) :
    ∃ i, V i = p := by
  obtain ⟨w,wn,wt,wx,wy⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! no
    have zw (j) : w j = 0 := le_antisymm (no j) (wn j)
    simp [zw] at wt
  have total : ∑ j, w j*(sgn*(V j).2) = 1 := by
    simp_rw [show ∀ j, w j*(sgn*(V j).2) = sgn*(w j*(V j).2) from fun j => by ring,
      ← mul_sum, wy, atFace]
  have top := exposed_saturation w (fun j => sgn*(V j).2) wn support wt total i hi
  have product (j : Fin 3) : w j*(V j).1 = w j*(V i).1 := by
    by_cases zero : w j = 0
    · simp [zero]
    · have jt := exposed_saturation w _ wn support wt total j
        (lt_of_le_of_ne (wn j) (Ne.symm zero))
      rw [single j i jt top]
  simp_rw [product, ← sum_mul, wt, one_mul] at wx
  exact ⟨i, Prod.ext wx (by
    rcases sg with e | e <;> rw [e] at top atFace <;> linarith)⟩

private theorem fourth_impossible (i j k l : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    False := by
  have h := card_le_univ ({i,j,k,l} : Finset (Fin 3))
  simp [ij,ik,il,jk,jl,kl] at h

private theorem opposite_signs_force_double (V : Fin 3 → Point) (sq : ∀ i, inSquare (V i))
    (hn : InHull V north) (hs : InHull V south) (p : Point) (px : p.1 ≠ 0)
    (hp : InHull V p) (ha : InHull V (A p)) : Doubles V 1 ∨ Doubles V (-1) := by
  by_contra! no
  obtain ⟨i, hi⟩ := singleton_exposed V north 1 (.inl rfl) hn
    (fun k => by simpa using (sq k).2.2.2) (by norm_num [north]) (by
      intro k l hk hl
      by_contra ne
      exact no.1 ⟨k,l,ne,by simpa using hk,by simpa using hl⟩)
  obtain ⟨j, hj⟩ := singleton_exposed V south (-1) (.inr rfl) hs
    (fun k => by have e := (sq k).2.2.1; linarith) (by norm_num [south]) (by
      intro k l hk hl
      by_contra ne
      exact no.2 ⟨k,l,ne,by linarith,by linarith⟩)
  have ij : i ≠ j := by
    intro e
    rw [e,hj] at hi
    have bad := congrArg Prod.snd hi
    norm_num [north,south] at bad
  obtain ⟨w,wn,_,wx,_⟩ := hp
  obtain ⟨v,vn,_,vx,_⟩ := ha
  obtain ⟨k,hk⟩ : ∃ k, (V k).1 ≠ 0 := by
    by_contra! h
    apply px
    simpa [h] using wx.symm
  have ik : i ≠ k := by intro e; exact hk (by rw [← e,hi]; rfl)
  have jk : j ≠ k := by intro e; exact hk (by rw [← e,hj]; rfl)
  have zeroOther (l : Fin 3) (lk : l ≠ k) : (V l).1 = 0 := by
    by_cases li : l = i
    · rw [li,hi]; rfl
    by_cases lj : l = j
    · rw [lj,hj]; rfl
    exact (fourth_impossible i j k l ij ik (Ne.symm li) jk (Ne.symm lj) (Ne.symm lk)).elim
  have collapse (t : Fin 3 → ℝ) : (∑ l, t l*(V l).1) = t k*(V k).1 := by
    apply sum_eq_single k
    · intro l _ lk
      rw [zeroOther l lk,mul_zero]
    · simp
  rw [collapse] at wx vx
  change v k*(V k).1 = -p.1 at vx
  have product : 0 ≤ (w k*(V k).1)*(v k*(V k).1) := by
    have h := mul_nonneg (mul_nonneg (wn k) (vn k)) (sq_nonneg (V k).1)
    nlinarith only [h]
  rw [wx,vx] at product
  nlinarith [sq_pos_of_ne_zero px]

end ChronologicalReplay.Order

open scoped BigOperators
namespace ChronologicalReplay.Order

/-- The final branch may use any height flip preserving distinct horizontal coordinates. -/
theorem transported_faces_flipping_contradiction (U V W : Fin 3 → Point) (a : ℝ) (ha : 0 < a)
    (move : Point → Point) (flip : ∀ p, (move p).2 = -p.2)
    (separate : ∀ p q, p.1 ≠ q.1 → (move p).1 ≠ (move q).1)
    (vSquare : ∀ i, inSquare (V i)) (wSquare : ∀ i, inSquare (W i))
    (hn : InHull U north) (hs : InHull U south) (hx : InHull U (a,0))
    (uv_id : ∀ i, InHull V (U i)) (uv_A : ∀ i, InHull V (A (U i)))
    (vw_id : ∀ i, InHull W (V i)) (vw_move : ∀ i, InHull W (move (V i))) : False := by
  obtain ⟨k,hk⟩ : ∃ i, (U i).1 ≠ 0 := by
    obtain ⟨w,_,_,wx,_⟩ := hx
    by_contra! h
    exact ha.ne' (by simpa [h] using wx.symm)
  have double := opposite_signs_force_double V vSquare (hull_mono U V north hn uv_id)
    (hull_mono U V south hs uv_id) (U k) hk (uv_id k) (uv_A k)
  rcases double with ⟨i,j,dist,hi,hj⟩ | ⟨i,j,dist,hi,hj⟩
  · exact two_faces_exceed_three _ (two_top W wSquare _ _ (vw_id i) (vw_id j) hi hj dist)
      (two_bottom W wSquare _ _ (vw_move i) (vw_move j) (by rw [flip,hi]) (by rw [flip,hj])
        (separate _ _ dist))
  · exact two_faces_exceed_three _ (two_top W wSquare _ _ (vw_move i) (vw_move j)
      (by rw [flip,hi]; norm_num) (by rw [flip,hj]; norm_num) (separate _ _ dist))
      (two_bottom W wSquare _ _ (vw_id i) (vw_id j) hi hj dist)

#print axioms transported_faces_flipping_contradiction
end ChronologicalReplay.Order
