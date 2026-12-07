module

public import Publication.Calibration.First
public import Publication.Calibration.ExactResponse

@[expose] public section

open scoped BigOperators
namespace Release

noncomputable def plantResponse {I : Type} [Fintype I] {d : Vec I} (R : Plant d) :=
  releaseResponse R.val R.property.2.1

namespace Coordinates
variable {m : ℕ}

theorem native_embed (d first : Vec (Native m)) (dp : ∀ i, 0 < d i)
    (active : first none ≠ 0 ∨ first (some none) ≠ 0) :
    ∃ (e : Vec (Tail m)) (embed : Plant e → Plant d)
      (query : Vec (Native m) → Vec (Tail m))
      (lift : Vec (Native m) → Vec (Tail m) → Vec (Native m)) (common : Vec (Native m)),
      (∀ i, 0 < e i) ∧ Function.Injective embed ∧
      (∀ R, plantResponse (embed R) first = common) ∧
      (∀ R f, plantResponse (embed R) f = lift f (plantResponse R (query f))) := by
  classical
  obtain ⟨R₀,x,y,hx,hy,hobs⟩ := first_native_reply d first dp active
  let common : Vec (Native m) := join x (pref y 0)
  have hp : 0 < x^2+y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  let n := √(x^2+y^2)
  have nn : n ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  let u := x/n
  let v := y/n
  have hn : u^2+v^2=1 := normalized_of_pair x y hp
  have hv : v ≠ 0 := div_ne_zero hy nn
  have align : rotate u v common = join n 0 := aligned_pair common hx (fun _ => rfl)
  let A := rotateMat u v R₀
  let a := A none none
  let c := cross A
  let B := lower A
  have ha : 0 < a := positive_pivot u v hn R₀ hobs.2.1
  let e : Vec (Tail m) := fun i => diag B i-c i*c i/a
  let query (f : Vec (Native m)) : Vec (Tail m) :=
    reducedForce a (rotate u v f none) c (fun i => rotate u v f (some i))
  let lift (f : Vec (Native m)) (z : Vec (Tail m)) : Vec (Native m) :=
    rotate u (-v) (join ((rotate u v f none-dot c z)/a) z)
  have cl : diag (rotateMat u (-v) (assemble a c B)) = d :=
    (reference_clamp u v hn R₀ hobs.1).trans hobs.2.2.1
  let S₀ := schur a c B
  have recover : nativeLift u v a c S₀ = R₀ := native_lift_recovers u v hn R₀ hobs.1
  have fixed : sym S₀ ∧ positive S₀ ∧ diag S₀ = e ∧
      n = (rotate u v first none-dot c 0)/a ∧ mv S₀ 0 = query first := by
    have cert := native_lift_fiber u v a hn hv ha c B S₀
      (fun _ : Unit => common) (fun _ => first)
    rw [recover,cl] at cert
    obtain ⟨sy,pos,di,eq⟩ := cert.mp ⟨hobs.1,hobs.2.1,hobs.2.2.1,fun _ => hobs.2.2.2⟩
    have h := eq ()
    rw [align] at h
    exact ⟨sy,pos,di,h⟩
  have ep (i : Tail m) : 0 < e i := by
    let ei : Vec (Tail m) := fun j => if j = i then 1 else 0
    have nz : ei ≠ 0 := by
      intro he
      have := congrFun he i
      simp [ei] at this
    have h := fixed.2.1 ei nz
    rw [← fixed.2.2.1]
    simpa [ei,dot,mv,ite_mul,mul_ite,diag] using h
  have plant (R : Plant e) : sym (nativeLift u v a c R.val) ∧
      positive (nativeLift u v a c R.val) ∧ diag (nativeLift u v a c R.val) = d ∧
      mv (nativeLift u v a c R.val) common = first := by
    have cert := native_lift_fiber u v a hn hv ha c B R.val
      (fun _ : Unit => common) (fun _ => first)
    rw [cl] at cert
    obtain ⟨sy,pos,di,eq⟩ := cert.mpr ⟨R.property.1,R.property.2.1,R.property.2.2,fun _ => by
      rw [align]
      exact ⟨fixed.2.2.2.1, by
        change mv R.val 0 = query first
        have hz (S : Mat (Tail m)) : mv S 0 = 0 := by funext i; simp [mv,dot]
        rw [hz] at *
        exact fixed.2.2.2.2⟩⟩
    exact ⟨sy,pos,di,eq ()⟩
  let embed (R : Plant e) : Plant d :=
    ⟨nativeLift u v a c R.val,(plant R).1,(plant R).2.1,(plant R).2.2.1⟩
  refine ⟨e,embed,query,lift,common,ep,?_,?_,?_⟩
  · intro R S eq
    have h := congrArg (fun p : Plant d => schur a c (lower (rotateMat u v p.val))) eq
    change schur a c (lower (rotateMat u v (nativeLift u v a c R.val))) =
      schur a c (lower (rotateMat u v (nativeLift u v a c S.val))) at h
    rw [schur_recovers u v a hn, schur_recovers u v a hn] at h
    exact Subtype.ext h
  · intro R
    exact releaseResponse_unique _ _ _ _ (plant R).2.2.2
  · intro R f
    let z := plantResponse R (query f)
    have cert := native_lift_fiber u v a hn hv ha c B R.val
      (fun _ : Unit => lift f z) (fun _ => f)
    have coord : rotate u v (lift f z) = join ((rotate u v f none-dot c z)/a) z :=
      rotate_forward_inverse u v hn _
    obtain ⟨_,_,_,eq⟩ := cert.mpr ⟨R.property.1,R.property.2.1,R.property.2.2,fun _ => by
      rw [coord]
      change ((rotate u v f none-dot c z)/a) = ((rotate u v f none-dot c z)/a) ∧
        mv R.val z = query f
      exact ⟨rfl,releaseResponse_measured _ _ _⟩⟩
    exact releaseResponse_unique _ _ _ _ (eq ())

end Release.Coordinates
