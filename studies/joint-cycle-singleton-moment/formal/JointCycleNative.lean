import JointCycleGoodArithmetic
import JointCycleBranchAggregate

open Finset
open scoped Classical

namespace JointCycle

def goodConstant (l : ℕ) : ℕ := (20*l+l^2+10)*2^(2*l)
def badConstant (l : ℕ) : ℕ := (2^l)^2*(6+2^(l+1))

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {t : ℕ} [Fact t.Prime] [CharP K t]

/-- Uniform all-good second moment and the original singleton deficit. -/
theorem native_good_and_singleton {l : ℕ} (hl : 2 ≤ l) (hK : Fintype.card K = t ^ 3) :
    let M := (t^3-1)^(2*(l+1))
    let C := goodConstant (l+1)
    let G := ∑ z : Fin (l+1) → Alphabet K × Alphabet K, goodFiber (t := t) z ^ 2
    t*G ≤ 2*t*M+C*M ∧ 2*t*M ≤ t*G+C*M ∧
      t*singletonDeficit (localTable (K := K) t) (l+1) ≤ C*M ∧
      (identityOutputs (K := K) (t := t) l).card * (t^3)^2 ≤ 2*(t^3)^(2*(l+1)) ∧
      t*(univ.filter (fun p => ¬ AllGood (K := K) (t := t) (l := l+1) p)).card ≤ 2*(l+1)*M := by
  let I := (identityOutputs (K := K) (t := t) l).card
  let X := ∑ z ∈ identityOutputs (K := K) (t := t) l,
    goodFiber (t := t) z * (goodFiber (t := t) z - 1)
  let D := (univ.filter fun p => ¬ AllGood (K := K) (t := t) (l := l+1) p).card
  have hn : 3 ≤ l+1 := by omega
  have hu := identityReturn_upper (t := t) (l := l) hK
  have hd := identityReturn_lower (t := t) hl hK
  rw [← identityOutputs_card] at hu hd
  have h1 : l+1-2=l-1 := by omega
  have h2 : l+1-3=l-2 := by omega
  have he := identity_arithmetic (I := I) (Fact.out : Nat.Prime t).two_le hn
    (by rw [h1,Nat.add_sub_cancel_right]; exact hu)
    (by rw [h1,h2,Nat.add_sub_cancel_right]; exact hd)
  have hg := good_numeric_bounds (I := I) (X := X) (D := D)
    (Fact.out : Nat.Prime t).two_le hn he (good_excess_bounds hK l)
    (bad_input_mass_add_good hK (l+1))
  dsimp only at hg ⊢
  rw [good_squared_eq, good_input_mass hK]
  refine ⟨hg.1,hg.2.1,?_,hg.2.2.2⟩
  exact (Nat.mul_le_mul_left _ (native_singleton_budget (K := K) (t := t) l)).trans
    (by simpa only [hK, goodConstant] using hg.2.2.1)

universe u

/-- A remaining bound on the good–bad cross term suffices for the exact
pinned theorem, since the good and bad squared norms are already controlled. -/
theorem statement_of_cross_bound
    (cross : ∀ l : ℕ, 2 ≤ l → ∃ C : ℕ,
      ∀ (t : ℕ) (K : Type u) [Fact (Nat.Prime t)] [Field K] [Fintype K] [DecidableEq K] [CharP K t],
        Fintype.card K = t^3 →
        t*(∑ z : Fin (l+1) → Alphabet K × Alphabet K, goodFiber (t := t) z*badFiber (t := t) z)
          ≤ C*(t^3-1)^(2*(l+1))) :
    statement.{u} := by
  intro n hn
  cases n with
  | zero => omega
  | succ l =>
    have hl : 2 ≤ l := by omega
    obtain ⟨C, hC⟩ := cross l hl
    refine ⟨goodConstant (l+1)+badConstant (l+1)+2*C, ?_⟩
    intro t K _ _ _ _ _ hK
    let M := (t^3-1)^(2*(l+1))
    let G := ∑ z : Fin (l+1) → Alphabet K × Alphabet K, goodFiber (t := t) z ^ 2
    let H := ∑ z : Fin (l+1) → Alphabet K × Alphabet K, badFiber (t := t) z ^ 2
    let X := ∑ z : Fin (l+1) → Alphabet K × Alphabet K, goodFiber (t := t) z*badFiber (t := t) z
    have hG := native_good_and_singleton hl hK
    have hH := bad_squared_bound hl hK
    have hX := hC t K hK
    change t*G ≤ 2*t*M+goodConstant (l+1)*M ∧
      2*t*M ≤ t*G+goodConstant (l+1)*M ∧ t*singletonDeficit (localTable (K := K) t) _ ≤
        goodConstant (l+1)*M ∧ _ ∧ _ at hG
    change t*H ≤ badConstant (l+1)*M at hH
    change t*X ≤ C*M at hX
    have he : secondMoment (localTable (K := K) t) (l+1) = G+H+2*X :=
      secondMoment_partition (localTable t) (AllGood (t := t))
    dsimp only
    rw [he]
    have hXM := Nat.mul_le_mul_left 2 hX
    have h2 : t*(G+H+2*X) = t*G+t*H+2*(t*X) := by ring
    rw [h2]
    rw [add_mul, add_mul, mul_assoc]
    change t*singletonDeficit (localTable (K := K) t) (l+1) ≤
        goodConstant (l+1)*M+badConstant (l+1)*M+2*(C*M) ∧
      t*G+t*H+2*(t*X)-2*t*M ≤ goodConstant (l+1)*M+badConstant (l+1)*M+2*(C*M) ∧
      2*t*M-(t*G+t*H+2*(t*X)) ≤ goodConstant (l+1)*M+badConstant (l+1)*M+2*(C*M)
    omega


/-- Every bad branch has the bad-row cap, so their disjoint sum is pointwise
bounded by that cap times the number of masks. -/
theorem badFiber_uniform_cap (hK : Fintype.card K = t^3) {l : ℕ}
    (z : Fin (l+1) → Alphabet K × Alphabet K) :
    badFiber (t := t) z ≤ 2^(l+1)*((t^3-1)/(t-1)) := by
  let S := (univ : Finset (Fin (l+1) → Bool)).erase (fun _ => true)
  let B := (t^3-1)/(t-1)
  have hS : S.card ≤ 2^(l+1) := by simpa using card_le_univ (s := S)
  rw [badFiber_eq_sum_masks]
  calc
    _ ≤ ∑ _ ∈ S, B := by
      apply sum_le_sum
      intro m hm
      have he : ∃ i, ¬ m i = true := by
        by_contra h
        push Not at h
        exact (mem_erase.mp hm).1 (funext h)
      obtain ⟨i, hi⟩ := he
      have h := branch_card_le_badRows (t := t) (fun j => m j = true) z i hi
      rwa [card_badRows hK] at h
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B hS

/-- The cross term needs no multiplier test on individual mixed branches.
The bad-root cap applies at every identity output, and their number is already
controlled by the all-good parameter count. -/
theorem native_cross_bound {l : ℕ} (hl : 2 ≤ l) (hK : Fintype.card K = t^3) :
    t*(∑ z : Fin (l+1) → Alphabet K × Alphabet K, goodFiber (t := t) z*badFiber (t := t) z)
      ≤ (2*(l+1)+4*2^(l+1)*2^(2*(l+1)))*(t^3-1)^(2*(l+1)) := by
  let n := l+1
  let Q := t^3
  let N := Q-1
  let B := N/(t-1)
  let M := N^(2*n)
  let L := 2^n
  let R := Q^(2*n)
  let D := (univ.filter fun p => ¬ AllGood (K := K) (t := t) (l := l+1) p).card
  let E := identityOutputs (K := K) (t := t) l
  let I := E.card
  let g (z : Fin (l+1) → Alphabet K × Alphabet K) := goodFiber (t := t) z
  let h (z : Fin (l+1) → Alphabet K × Alphabet K) := badFiber (t := t) z
  have hg := native_good_and_singleton hl hK
  have hI : I*Q^2 ≤ 2*R := hg.2.2.2.1
  have hD : t*D ≤ 2*n*M := hg.2.2.2.2
  have ht := (Fact.out : Nat.Prime t).two_le
  have htQ : t ≤ Q := by simpa [Q] using Nat.pow_le_pow_right (show 1≤t by omega) (show 1≤3 by decide)
  have hN : N+1=Q := by dsimp [N]; omega
  have hQ2N : Q≤2*N := by omega
  have hRM : R≤2^(2*n)*M := by simpa [R,M,mul_pow] using Nat.pow_le_pow_left hQ2N (2*n)
  have hB : t*B≤2*Q := by
    have hd : (t-1) ∣ N := by
      dsimp [Q,N]
      simpa using Nat.pow_sub_one_dvd_pow_sub_one t (show 1 ∣ 3 by decide)
    have hh : B*(t-1)=N := Nat.div_mul_cancel hd
    calc
      _ ≤ (2*(t-1))*B := Nat.mul_le_mul_right _ (by omega)
      _ = 2*N := by rw [mul_assoc,mul_comm (t-1) B,hh]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hpoint (z) : g z*h z ≤ h z + if z∈E then Q*(L*B) else 0 := by
    by_cases hz : z∈E
    · rw [ite_eq_left hz]
      have hg := (goodFiber_eq_branch (t := t) z).trans_le (goodBranch_card_le_field z)
      rw [hK] at hg
      exact (Nat.mul_le_mul hg (badFiber_uniform_cap hK z)).trans (Nat.le_add_left ..)
    · rw [ite_eq_right hz,add_zero]
      have he : ¬ IdentityReturn (t := t) z := fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hg := (goodFiber_eq_branch (t := t) z).trans_le (goodBranch_card_le_one_of_not_identity z he)
      exact (Nat.mul_le_mul_right _ hg).trans_eq (one_mul _)
  have hsum : (∑ z,g z*h z) ≤ D + I*(Q*(L*B)) := by
    have he := sum_le_sum (s := univ) (fun z _ => hpoint z)
    rw [sum_add_distrib,← sum_filter,sum_const] at he
    have hE : (univ.filter fun z => z ∈ E) = E := by ext z; simp
    rw [hE] at he
    have hs : ∑ z,h z = D := sum_partFiber_card _ _
    rw [hs] at he
    exact he
  have herror : t*(I*(Q*(L*B))) ≤ (4*L)*2^(2*n)*M := by
    calc
      _ = L*((t*B)*(I*Q)) := by ring
      _ ≤ L*((2*Q)*(I*Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
      _ = (2*L)*(I*Q^2) := by ring
      _ ≤ (2*L)*(2*R) := Nat.mul_le_mul_left _ hI
      _ = (4*L)*R := by ring
      _ ≤ (4*L)*(2^(2*n)*M) := Nat.mul_le_mul_left _ hRM
      _ = _ := by ring
  change t*(∑ z,g z*h z) ≤ (2*n+4*L*2^(2*n))*M
  apply (Nat.mul_le_mul_left _ hsum).trans
  rw [mul_add,add_mul]
  exact Nat.add_le_add hD herror

theorem statement_proof : statement.{u} := by
  apply statement_of_cross_bound
  intro l hl
  refine ⟨2*(l+1)+4*2^(l+1)*2^(2*(l+1)),?_⟩
  intro t K _ _ _ _ _ hK
  exact native_cross_bound hl hK

#print axioms statement_proof

end JointCycle
