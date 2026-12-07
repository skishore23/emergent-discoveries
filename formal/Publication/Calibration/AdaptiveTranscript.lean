module

public import Publication.CalibrationSpec
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace AdaptiveTranscript

def Policy.lower {V U : Type*} (query : V → U) (lift : V → U → V) {k : ℕ} :
    Policy V k → Policy U k
  | .done => .done
  | .ask force next => .ask (query force) (fun answer => (next (lift force answer)).lower query lift)

theorem Policy.relay {V U : Type*} (query : V → U) (lift : V → U → V)
    (r s : U → U) {k : ℕ} (p : Policy V k)
    (same : (p.lower query lift).answers r = (p.lower query lift).answers s) :
    p.answers (fun f => lift f (r (query f))) =
      p.answers (fun f => lift f (s (query f))) := by
  induction p with
  | done => rfl
  | ask force next ih =>
    change r (query force) :: ((next (lift force (r (query force)))).lower query lift).answers r =
      s (query force) :: ((next (lift force (s (query force)))).lower query lift).answers s at same
    obtain ⟨first, rest⟩ := List.cons.inj same
    simp only [← first] at rest
    unfold Policy.answers
    rw [← first]
    rw [ih (lift force (r (query force))) rest]

/-- Sufficient hypotheses for a lower bound on deterministic adaptive policies.
A fixed smaller family embeds in the larger family after one common response. -/
structure Family where
  Dimension : ℕ → Type
  Vector : ℕ → Type
  Plant : {n : ℕ} → Dimension n → Type
  response : {n : ℕ} → {d : Dimension n} → Plant d → Vector n → Vector n
  base : ∀ n (d : Dimension n), 2 ≤ n → ∃ (r s : Plant d), r ≠ s
  reduce : ∀ n (d : Dimension (n+1)) (first : Vector (n+1)),
    ∃ (e : Dimension n) (embed : Plant e → Plant d)
      (query : Vector (n+1) → Vector n)
      (lift : Vector (n+1) → Vector n → Vector (n+1)) (common : Vector (n+1)),
      Function.Injective embed ∧
      (∀ r, response (embed r) first = common) ∧
      (∀ r f, response (embed r) f = lift f (response r (query f)))

/-- Below the stated query bound two *fixed* plants share the whole observed
transcript of any deterministic policy, hence also share its chosen forces. -/
theorem Family.indistinguishable (F : Family) :
    ∀ k n (d : F.Dimension n) (p : Policy (F.Vector n) k), k+1 < n →
      ∃ (r s : F.Plant d), r ≠ s ∧ p.answers (F.response r) = p.answers (F.response s) := by
  intro k
  induction k with
  | zero =>
      intro n d p bound
      obtain ⟨r, s, distinct⟩ := F.base n d (by omega)
      cases p
      exact ⟨r, s, distinct, rfl⟩
  | succ k ih =>
      intro n d p bound
      cases n with
      | zero => omega
      | succ n =>
        cases p with
        | ask first next =>
          obtain ⟨e, embed, query, lift, common, injective, first_eq, response_eq⟩ :=
            F.reduce n d first
          obtain ⟨r, s, distinct, rest⟩ := ih n e ((next common).lower query lift) (by omega)
          refine ⟨embed r, embed s, ?_, ?_⟩
          · exact fun h => distinct (injective h)
          · simp only [Policy.answers, first_eq]
            have relay := (next common).relay query lift (F.response r) (F.response s) rest
            exact congrArg (List.cons common) (by simpa only [← response_eq] using relay)


end AdaptiveTranscript
