# Exact joint replay with finite shared state

A device generates a uniform three-bit word and is supposed to read back the same word twice. An emulator can retain one of three shared states. Each read knows that state and has its own independent random tape. The ideal joint distribution gives probability (1/8) to each equal pair and zero to each unequal pair.

Use three disjoint groups of words. Give the first group two words with amplitudes (1,1), the second two words with amplitudes (1,sqrt{3}-1), and the third a single word with amplitude (1). Draw their shared states with probabilities (4/8,3/8,1/8). In each read, draw a word from the chosen group with probability proportional to its amplitude. The overlap with the ideal law is ((4+(sqrt{3}-1)^2)/8). The smallest achievable joint total variation is (sqrt{3}/4), about 0.433. If either read must itself be exactly uniform on all eight words, the smallest joint error is instead (5/8). Choosing any partition into three nonempty blocks, choosing a block proportional to size, and drawing both reads independently and uniformly within it attains (5/8) while making both reads uniform.

## General result

Let (n) be the number of equiprobable labels and (1le mle n) the number of available shared states. Given the state (s), the two readers sample from normalized distributions (a_s,b_s). They share no other random variable. A state of probability zero may be unused. The unit of error is total variation of the full joint distributions, (	frac12sum_{ij}|Q_{ij}-mathbf{1}_{i=j}/n|).

Set (q=lfloorsqrt{n/m}
floor), (d=n-mq^2), and write (d=(2q+1)r+w) with (0le w<2q+1). Put (f=sqrt{q^2+w}-q). The exact minimum joint error is

\[
1-\frac{mq+r+f^2}{n}.
\]

The exact minimum with either prescribed uniform marginal is (1-m/n). The same value is attained with both marginals uniform. For (m=n), allocating one state to each label reproduces the joint law exactly. The allowed model is a probability mixture of (m) products with arbitrary real probabilities. Per-tick storage within a single fixed read can vary, provided the only persistent information shared between the reads is the selected state.

## Proof structure

Split each scaled clipped diagonal mass \(n\min(1/n,Q_{ii})\) among its component contributions. If the resulting allocation is (u_{si}), the total of \( (\sum_i \sqrt{u_{si}})^2\) over states can be at most (n) by Cauchy–Schwarz. The sum of squared root totals is concave on the coordinate box. At fixed total mass, move two fractional coordinates to the endpoints of their feasible line segment. One direction never increases cost. Iteration gives a corner with integral entries except for one optional fraction. The cost of the unit counts is smallest when spread across states as evenly as possible, with the fractional root added to a smaller row. The construction assigns every positive entry to its own label, then normalizes the row roots to give two lawful draws.

For an exactly uniform first marginal, every quantity (w_sa_s(i)) is at most (1/n). In each component, summing this against the probabilities (b_s(i)) contributes at most (1/n) on the diagonal. Interchanging the endpoints proves the same bound for a uniform second marginal. A partition with block probabilities proportional to block size meets the bound.

The ordinary Cauchy–Schwarz overlap bound gives TV at least (1-sqrt{m/n}). It is tight when (n=mq^2) and can be strictly weaker between squares. Exact breakpoint enumeration independently confirms the two open development examples ((n,m)=(4,2)) and ((8,3)). The Python verifier checks both exact joint tables and each of the three marginal constraints using arithmetic in (mathbb Q(sqrt 3)). An ordinary derivation reaches the same optimum. No matched research-system advantage was measured.

```sh
python3 -B studies/finite-shared-state-replay/replay.py
python3 -B formal/check.py
```

## Related work and scope

Normalized nonnegative factorizations are standard models for finite shared randomness. The parameter here is a hard bound on its number of states and the target is a single uniform diagonal law. Common-information results optimize entropy or asymptotic rate and give a broader framework. The potential application is deciding whether a simulator or a compressed record can reproduce a pair of dependent outputs from a bounded shared state even when each output must stay calibrated. Physical system fit and other joint laws require separate evidence. The reviewed literature did not identify the exact finite curve with this calibration constraint. [Braun, Jain, Lee and Pokutta on nonnegative rank](https://eccc.weizmann.ac.il/report/2013/158/revision/3/download/) · [Sudan, Tyagi and Watanabe on generating correlation](https://arxiv.org/abs/1904.09563) · [Kumar, Li and El Gamal on exact common information](https://arxiv.org/abs/1402.0062)

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace ReplaySpec

open scoped BigOperators

/-- A shared state with `m` values and independent local draws from two distributions
on `n` labels conditional on the state. Zero-weight states are permitted. -/
structure Law (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n m : ℕ) where
  w : Fin m → K
  a : Fin m → Fin n → K
  b : Fin m → Fin n → K
  wn : ∀ s, 0 ≤ w s
  an : ∀ s i, 0 ≤ a s i
  bn : ∀ s i, 0 ≤ b s i
  wt : ∑ s, w s = 1
  atotal : ∀ s, ∑ i, a s i = 1
  btotal : ∀ s, ∑ i, b s i = 1

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Law.joint {n m : ℕ} (l : Law K n m) (i j : Fin n) : K :=
  ∑ s, l.w s * l.a s i * l.b s j

def diagonal {n : ℕ} (i j : Fin n) : K := if i = j then 1/(n : K) else 0

def Law.tv {n m : ℕ} (l : Law K n m) : K :=
  (∑ i, ∑ j, |l.joint i j - diagonal i j|)/2

def Law.firstUniform {n m : ℕ} (l : Law ℝ n m) : Prop :=
  ∀ i, ∑ j, l.joint i j = 1/(n : ℝ)

def Law.secondUniform {n m : ℕ} (l : Law ℝ n m) : Prop :=
  ∀ j, ∑ i, l.joint i j = 1/(n : ℝ)

def base (n m : ℕ) : ℕ := Nat.sqrt (n / m)

def remainder (n m : ℕ) : ℕ := n - m * (base n m)^2

def largeRows (n m : ℕ) : ℕ := remainder n m / (2 * base n m + 1)

def residue (n m : ℕ) : ℕ := remainder n m % (2 * base n m + 1)

noncomputable def fractionalRoot (n m : ℕ) : ℝ :=
  Real.sqrt ((base n m : ℝ)^2 + residue n m) - (base n m : ℝ)

noncomputable def optimum (n m : ℕ) : ℝ :=
  1 - (((m * base n m + largeRows n m : ℕ) : ℝ) + (fractionalRoot n m)^2) / n

/-- The two minima are attained. Requiring either marginal to be uniform
already gives the lower bound realized with both marginals uniform. -/
def statement : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    ((∀ l : Law ℝ n m, optimum n m ≤ l.tv) ∧ (∃ l : Law ℝ n m, l.tv = optimum n m)) ∧
    ((∀ l : Law ℝ n m, l.firstUniform ∨ l.secondUniform → 1 - (m : ℝ)/n ≤ l.tv) ∧
      (∃ l : Law ℝ n m, l.firstUniform ∧ l.secondUniform ∧ l.tv = 1 - (m : ℝ)/n))

end ReplaySpec
```

[Independent scope and significance review](../../formal/reviews/finite-shared-state-replay.json)

<!-- END LEAN CLAIM -->
