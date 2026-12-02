import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import SOA.Solomonoff.Merging.Density

set_option autoImplicit false

/-!
# Smolin's Principle of Precedence is a Pólya urn: lock-in to a Beta/Dirichlet-random law

*The Autodidactic Universe* (§4.2) states the Principle of Precedence (Smolin 2012) as follows:
"Given each choice of preparation and measurement, there is an ensemble of past quantum
processes. The principle says our system must pick out one of those randomly and copy its
output. If that ensemble is large enough, the process of evolution via precedent converges to
time-independent probabilities." and (§4.2.1) "As per the prescription for precedence, the first
measurement of a given state in 'cosmic history' will be completely random."

§4.5.2 adds an exploration parameter: "Let us define an exploration parameter ξ ∈ [0, 1] … One
then samples a random variable from the unit interval, and accepts the update … if the random
variable is less than ξ. If it is greater than ξ, then the update depends on previous states
according to f … we either use a uniform measure or a learned measure to decide the next move.
Over the course of the walk, the exploration parameter moves from one extreme to the other, so
that initial updates are all random and ultimately updates are all determined according to
prior updates."

We formalise the precedence rule for a fixed preparation context with a finite outcome set `Ω`.
"Pick one past instance uniformly and copy its output" means: after history `h`, the next outcome
is `k` with probability `count k h / |h|`. With prior pseudo-counts `a : Ω → ℝ` (a reservoir of
`a k` virtual precedents of outcome `k`) the rule is the Pólya / Blackwell–MacQueen urn
`P(next = k | h) = (a k + count k h) / (∑ a + |h|)` (`predictive`).

## Main results

*Combinatorics (any finite `Ω`).*
* `seqProbFrom_eq`: the probability of a continuation is a ratio of rising factorials
  `∏ₖ (a k + cₖ)⁽ᵐᵏ⁾ / (∑ a + |h|)⁽|xs|⁾`; `seqProb_perm`: **exchangeability**.
* `litProb_cons`: **the literal rule locks in on its first outcome.** If the first outcome is
  drawn from `u` and every later outcome copies a uniformly chosen precedent, the run is constant
  with probability one.
* `exploreRule_eq_predictive`: with exploration `ξₙ = θ / (θ + n)`, base measure `u`, and §4.5.2's
  precedence function `f` specialised to §4.2's uniform copy rule, the exploration rule *is* the
  Pólya urn with pseudo-counts `θ u`; `exploreRule_not_exchangeable`: a constant rate
  `ξ ∈ (0, 1)` is not exchangeable.

*Two outcomes: the limit and its law.*
* `polyaFreq_martingale`, `ae_tendsto_polyaLimit`: the predictive probability `Zₙ` of `true` is a
  bounded martingale and converges almost surely to `Z∞ ∈ [0, 1]`;
  `tendsto_freq_sub_polyaFreq`: the empirical frequencies follow it.
* `integral_polyaLimit_pow`: **all moments**, `E Z∞ᵏ = (a true)⁽ᵏ⁾ / (∑ a)⁽ᵏ⁾`, obtained from
  exchangeability (`P(next k outcomes true | first n) → Z∞ᵏ`, and its mean is `P(first k true)`).
* `ext_of_forall_integral_pow_eq`: probability measures carried by `[0, 1]` are determined by
  their moments (Weierstrass); `integral_pow_betaMeasure`: the moments of `Beta(α, β)`.
* `map_polyaLimit`: **the limit law is `Beta(a true, a false)`** (Pólya 1930's theorem for the
  urn). `polyaLimit_not_ae_const` and `variance_polyaLimit` (`Var Z∞ = μ(1-μ)/(T+1)`) are its
  shadows, proved directly.

*Finitely many outcomes.*
* `urnMeasure`: the precedence process on `ℕ → Ω` (independent draws on the tree of histories,
  read along the path they select); `urnMeasure_seqCyl`: its cylinder probabilities are `seqProb`.
* `map_coarse_urnMeasure`: **lumping**: "outcome `k` or not" is the two-outcome urn with
  reservoir `(a k, ∑ a - a k)`.
* `ae_tendsto_urnLimit`: every predictive probability converges almost surely; the limits
  `Lₖ ∈ [0, 1]` sum to `1`.
* `map_urnLimit`: `Lₖ ∼ Beta(a k, ∑ a - a k)`, the marginals of `Dirichlet(a)`.
* `integral_prod_urnLimit_pow`: **the joint moments are Dirichlet's**,
  `E ∏ₖ Lₖ^{mₖ} = ∏ₖ (a k)⁽ᵐᵏ⁾ / (∑ a)⁽∑ m⁾`.

## Fidelity

* **Source claims**: quoted above. The paper gives no formula; the urn is the direct reading of
  "pick out one of those randomly and copy its output", and the pseudo-counts encode the
  reservoir that the paper calls "that ensemble".
* **Verdict on "converges to time-independent probabilities"**: the probabilities do converge
  almost surely, but to a *random* law fixed by the early history: exactly `Beta(a true, a false)`
  for two outcomes, with Dirichlet marginals and Dirichlet joint moments for more. Different runs
  ("universes" following the same principle) settle on different laws; none is selected. In the
  literal reading (no reservoir) the limit is the point mass on the first, uniformly random,
  outcome (`litProb_cons`); this is the case the qualifier "if that ensemble is large enough"
  excludes, and Smolin 2012 §3 says so. The qualifier is quantified by `variance_polyaLimit`: a
  reservoir of `T` precedents with frequency `μ` pins the eventual law to `μ` within standard
  deviation `√(μ(1-μ)/(T+1))`, and never exactly.
* **What is classical.** The Beta/Dirichlet limit of the Pólya urn is classical (Pólya 1930;
  Blackwell–MacQueen 1973 for the Dirichlet-process generalisation); the proofs here are via the
  moment method, not cited. Not formalised: the identification of the *joint* law as the
  Dirichlet distribution (Mathlib has no Dirichlet distribution; the joint moments, which
  determine a law on the simplex, are proved), and a.s. convergence for constant `ξ`.
* **Negative tests**: `polyaLimit_not_ae_const` refutes "precedence converges to a fixed law";
  `exploreRule_not_exchangeable` refutes "every exploration schedule is exchangeable";
  `map_urnLimit` needs `a k < ∑ a` (with a single outcome of positive weight the limit is the
  constant `1`, not Beta).
* **Non-vacuity**: every hypothesis (`0 ≤ a`, `0 < ∑ a`, or `0 < a true`, `0 < a false`) holds for
  the uniform reservoir `a = 1` (Laplace's rule of succession).

## Bibliography

* S. Alexander, W. J. Cunningham, J. Lanier, L. Smolin, S. Stanojevic, M. W. Toomey,
  D. Wecker, *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §4.2, §4.5.2.
* L. Smolin, *Precedence and freedom in quantum physics*, arXiv:1205.3707 (2012), cited by the
  paper as [52]. Postulate 6: "The outcome of a measurement, M, on a system, S, is a randomly
  chosen member of M(E, S), the ensemble of outcomes of past instances of that measurement on
  identically prepared systems, in the case that the number of such precedents is large." §3
  states the lock-in of `litProb_cons`: "the first result with no precedence would be chosen
  randomly and that result would be the sole precedent for the second result, which would imply
  that all future measurements would repeat the first random choice".
* (Background, not directly relied on: G. Pólya, *Sur quelques points de la
  théorie des probabilités*, Ann. Inst. H. Poincaré 1 (1930); D. Blackwell, J. B. MacQueen,
  *Ferguson distributions via Pólya urn schemes*, Ann. Statist. 1 (1973) 353–355.)
-/

open MeasureTheory Filter Topology SOA.Solomonoff
open scoped ENNReal

namespace SOA.Papers.Autodidactic

/-! ## Part I. The precedence rule as an urn -/

section Combinatorics

open Finset

/-- The rising factorial `x (x + 1) ⋯ (x + n - 1)`. -/
def rising (x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (x + i)

@[simp] theorem rising_zero (x : ℝ) : rising x 0 = 1 := by simp [rising]

theorem rising_succ (x : ℝ) (n : ℕ) : rising x (n + 1) = x * rising (x + 1) n := by
  unfold rising
  rw [prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => by ring

theorem rising_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < rising x n :=
  prod_pos fun i _ => by positivity

theorem rising_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ rising x n :=
  prod_nonneg fun i _ => by positivity

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem sum_count_eq_length (h : List Ω) : ∑ k, (h.count k : ℝ) = h.length := by
  have : ∑ k, h.count k = h.length := by
    simpa using Multiset.sum_count_eq_card (s := univ) (m := (h : Multiset Ω))
      (fun _ _ => mem_univ _)
  exact_mod_cast this

/-- The precedence rule with a reservoir of `a k` virtual precedents of outcome `k`: after the
history `h`, the next outcome is `k` with probability `(a k + count k h) / (∑ a + |h|)`. -/
noncomputable def predictive (a : Ω → ℝ) (h : List Ω) (k : Ω) : ℝ :=
  (a k + h.count k) / (∑ j, a j + h.length)

theorem predictive_nonneg {a : Ω → ℝ} (ha : ∀ k, 0 ≤ a k) (h : List Ω) (k : Ω) :
    0 ≤ predictive a h k :=
  div_nonneg (by have := ha k; positivity)
    (by have := Finset.sum_nonneg fun j (_ : j ∈ univ) => ha j; positivity)

theorem sum_predictive {a : Ω → ℝ} (ha : 0 < ∑ j, a j) (h : List Ω) :
    ∑ k, predictive a h k = 1 := by
  unfold predictive
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_count_eq_length]
  exact div_self (by positivity)

/-- The probability that the outcomes after history `h` are `xs`, in order. -/
noncomputable def seqProbFrom (a : Ω → ℝ) : List Ω → List Ω → ℝ
  | _, [] => 1
  | h, x :: xs => predictive a h x * seqProbFrom a (h ++ [x]) xs

/-- The law of the first `|xs|` outcomes of the precedence process. -/
noncomputable def seqProb (a : Ω → ℝ) (xs : List Ω) : ℝ := seqProbFrom a [] xs

/-- **Closed form.** The probability of a continuation is a ratio of rising factorials; it
depends on `xs` only through its counts. -/
theorem seqProbFrom_eq {a : Ω → ℝ} (hpos : 0 < ∑ j, a j) (h xs : List Ω) :
    seqProbFrom a h xs = (∏ k, rising (a k + h.count k) (xs.count k)) /
      rising (∑ j, a j + h.length) xs.length := by
  induction xs generalizing h with
  | nil => simp [seqProbFrom]
  | cons x xs ih =>
    have _ := hpos
    rw [seqProbFrom, ih, predictive]
    have hnum : ∀ k, rising (a k + h.count k) ((x :: xs).count k) =
        (if k = x then a x + h.count x else 1) *
          rising (a k + (h ++ [x]).count k) (xs.count k) := by
      intro k
      by_cases hk : k = x
      · subst hk
        simp only [List.count_cons_self, List.count_append,
          rising_succ, ite_true, List.count_nil]
        push_cast; ring_nf
      · simp [List.count_append, hk, Ne.symm hk]
    rw [Fintype.prod_congr _ _ hnum, Finset.prod_mul_distrib, Fintype.prod_ite_eq' x,
      List.length_cons, rising_succ, List.length_append,
      List.length_singleton, div_mul_div_comm]
    push_cast
    ring_nf

/-- **Exchangeability.** The law of the precedence process is invariant under permutations of
the outcomes. -/
theorem seqProb_perm {a : Ω → ℝ} (hpos : 0 < ∑ j, a j) {xs ys : List Ω}
    (hp : xs.Perm ys) : seqProb a xs = seqProb a ys := by
  unfold seqProb
  rw [seqProbFrom_eq hpos, seqProbFrom_eq hpos, hp.length_eq]
  simp_rw [hp.count_eq]

theorem seqProbFrom_append_singleton (a : Ω → ℝ) (h xs : List Ω) (y : Ω) :
    seqProbFrom a h (xs ++ [y]) = seqProbFrom a h xs * predictive a (h ++ xs) y := by
  induction xs generalizing h with
  | nil => simp [seqProbFrom]
  | cons x xs ih =>
    rw [List.cons_append, seqProbFrom, seqProbFrom, ih, List.append_assoc, List.singleton_append]
    ring

/-- The one-step extension: `P(xs ++ [y]) = P(xs) · P(y | xs)`. -/
theorem seqProb_append_singleton (a : Ω → ℝ) (xs : List Ω) (y : Ω) :
    seqProb a (xs ++ [y]) = seqProb a xs * predictive a xs y := by
  simpa [seqProb] using seqProbFrom_append_singleton a [] xs y

/-- Consistency: the laws of the first `n` outcomes are marginals of each other. -/
theorem sum_seqProb_append_singleton {a : Ω → ℝ} (hpos : 0 < ∑ j, a j) (xs : List Ω) :
    ∑ y, seqProb a (xs ++ [y]) = seqProb a xs := by
  simp_rw [seqProb_append_singleton, ← Finset.mul_sum, sum_predictive hpos, mul_one]

theorem seqProbFrom_nonneg {a : Ω → ℝ} (ha : ∀ k, 0 ≤ a k) (h xs : List Ω) :
    0 ≤ seqProbFrom a h xs := by
  induction xs generalizing h with
  | nil => simp [seqProbFrom]
  | cons y ys ih => exact mul_nonneg (predictive_nonneg ha h y) (ih _)

theorem seqProb_nonneg {a : Ω → ℝ} (ha : ∀ k, 0 ≤ a k) (xs : List Ω) : 0 ≤ seqProb a xs :=
  seqProbFrom_nonneg ha [] xs

/-! ### The literal rule: no reservoir -/

/-- With no reservoir, after a history made only of `x` the rule copies `x` with certainty. -/
theorem seqProbFrom_zero_replicate {m : ℕ} (hm : 0 < m) (x : Ω) (xs : List Ω) :
    seqProbFrom (0 : Ω → ℝ) (List.replicate m x) xs = if ∀ y ∈ xs, y = x then 1 else 0 := by
  induction xs generalizing m with
  | nil => simp [seqProbFrom]
  | cons y xs ih =>
    rw [seqProbFrom, predictive]
    have hrep : List.replicate m x ++ [x] = List.replicate (m + 1) x := by
      rw [List.replicate_succ']
    by_cases hy : y = x
    · subst hy
      rw [hrep, ih (Nat.succ_pos m)]
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [List.count_replicate_self, this]
    · have hc : (List.replicate m x).count y = 0 := by
        rw [List.count_replicate]; simp [Ne.symm hy]
      simp [hc, hy]

/-- The literal Principle of Precedence: the first outcome is drawn from `u` ("completely
random"), every later one copies a uniformly chosen precedent. -/
noncomputable def litProb (u : Ω → ℝ) : List Ω → ℝ
  | [] => 1
  | x :: xs => u x * seqProbFrom (0 : Ω → ℝ) [x] xs

/-- **Lock-in of the literal rule.** A run has positive probability only if it is constant, and
then its probability is that of its first outcome. -/
theorem litProb_cons (u : Ω → ℝ) (x : Ω) (xs : List Ω) :
    litProb u (x :: xs) = if ∀ y ∈ xs, y = x then u x else 0 := by
  rw [litProb, show [x] = List.replicate 1 x from rfl, seqProbFrom_zero_replicate one_pos]
  split_ifs <;> simp

/-! ### Exploration (§4.5.2) -/

/-- §4.5.2's exploration mixing, transplanted to a fixed preparation context with the precedence
function specialised to §4.2's copy rule: with probability `ξ n` (where `n = |h|`) sample the base
measure `u`, otherwise copy a uniformly chosen precedent. The first step samples `u`. -/
noncomputable def exploreRule (ξ : ℕ → ℝ) (u : Ω → ℝ) (h : List Ω) (k : Ω) : ℝ :=
  if h = [] then u k else ξ h.length * u k + (1 - ξ h.length) * (h.count k / h.length)

/-- **The Blackwell–MacQueen schedule.** With `ξₙ = θ / (θ + n)` the exploration rule (with
uniform copying as the precedence function) is the Pólya urn with pseudo-counts `θ u`. -/
theorem exploreRule_eq_predictive {θ : ℝ} (hθ : 0 < θ) {u : Ω → ℝ} (hu : ∑ k, u k = 1)
    (h : List Ω) (k : Ω) :
    exploreRule (fun n => θ / (θ + n)) u h k = predictive (θ • u) h k := by
  have hsum : ∑ j, (θ • u) j = θ := by
    simp [Pi.smul_apply, ← Finset.mul_sum, hu]
  rw [exploreRule, predictive, hsum]
  split_ifs with hh
  · subst hh; simp only [List.count_nil, List.length_nil, Nat.cast_zero, add_zero, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  · have hn : (0 : ℝ) < h.length := by
      exact_mod_cast List.length_pos_iff.2 hh
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- With `ξ = 0` after the first step, the exploration rule is the literal precedence rule. -/
theorem exploreRule_zero_eq_predictive (u : Ω → ℝ) {h : List Ω} (hh : h ≠ []) (k : Ω) :
    exploreRule (fun _ => 0) u h k = predictive (0 : Ω → ℝ) h k := by
  simp [exploreRule, predictive, hh]

/-- The probability of a run under the exploration rule. -/
noncomputable def exploreProbFrom (ξ : ℕ → ℝ) (u : Ω → ℝ) : List Ω → List Ω → ℝ
  | _, [] => 1
  | h, x :: xs => exploreRule ξ u h x * exploreProbFrom ξ u (h ++ [x]) xs

omit [Fintype Ω] in
/-- **A constant exploration rate breaks exchangeability.** With two distinct outcomes `x ≠ y`,
`u x = u y = 1/2` and a constant `ξ ∈ (0, 1)`, the runs `x x y` and `y x x` have different
probabilities. -/
theorem exploreRule_not_exchangeable {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {u : Ω → ℝ} {x y : Ω}
    (hxy : x ≠ y) (hux : u x = 1 / 2) (huy : u y = 1 / 2) :
    exploreProbFrom (fun _ => ξ) u [] [x, x, y] ≠ exploreProbFrom (fun _ => ξ) u [] [y, x, x] := by
  simp only [exploreProbFrom, exploreRule, List.nil_append, List.cons_append, List.cons_ne_nil,
    ite_true, ite_false, List.length_cons, List.length_nil, List.count_cons, List.count_nil,
    beq_iff_eq, hxy, Ne.symm hxy, hux, huy]
  simp
  intro h
  nlinarith [mul_pos hξ0 (sub_pos.2 hξ1), mul_pos (mul_pos hξ0 hξ0) (sub_pos.2 hξ1)]


/-- The martingale identity of the precedence urn: the expected next predictive probability is
the current one. -/
theorem sum_predictive_append_mul {a : Ω → ℝ}
    (hpos : 0 < ∑ j, a j) (h : List Ω) (k : Ω) :
    ∑ b, predictive a (h ++ [b]) k * predictive a h b = predictive a h k := by
  set T := ∑ j, a j + h.length with hT
  have hT0 : 0 < T := by positivity
  have hpred : ∀ b, predictive a (h ++ [b]) k =
      (a k + h.count k + if b = k then 1 else 0) / (T + 1) := by
    intro b
    rw [predictive, List.count_append, List.length_append, List.count_singleton]
    by_cases hb : b = k <;> simp [hb, hT] <;> ring
  simp_rw [hpred, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_predictive hpos, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq' k]
  rw [predictive, ← hT]
  field_simp

theorem predictive_le_one {a : Ω → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (h : List Ω) (k : Ω) : predictive a h k ≤ 1 := by
  rw [← sum_predictive hpos h]
  exact Finset.single_le_sum (fun j _ => predictive_nonneg ha h j) (Finset.mem_univ k)

theorem seqProbFrom_append (a : Ω → ℝ) (h w xs : List Ω) :
    seqProbFrom a h (w ++ xs) = seqProbFrom a h w * seqProbFrom a (h ++ w) xs := by
  induction w generalizing h with
  | nil => simp [seqProbFrom]
  | cons x w ih =>
    rw [List.cons_append, seqProbFrom, seqProbFrom, ih, List.append_assoc, List.singleton_append]
    ring

theorem seqProb_append (a : Ω → ℝ) (w xs : List Ω) :
    seqProb a (w ++ xs) = seqProb a w * seqProbFrom a w xs := by
  simpa [seqProb] using seqProbFrom_append a [] w xs

theorem seqProbFrom_le_one {a : Ω → ℝ} (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j)
    (h xs : List Ω) : seqProbFrom a h xs ≤ 1 := by
  induction xs generalizing h with
  | nil => simp [seqProbFrom]
  | cons x xs ih =>
    rw [seqProbFrom]
    exact (mul_le_mul (predictive_le_one ha hpos h x) (ih _)
      (seqProbFrom_nonneg ha _ _) zero_le_one).trans (by norm_num)

end Combinatorics

section Words

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {a : Ω → ℝ}

/-- Summing the urn over all continuations of length `n` returns the probability of the prefix. -/
theorem sum_words_seqProb_append (hpos : 0 < ∑ j, a j) (x : List Ω) (n : ℕ) :
    ∑ w ∈ words Ω n, seqProb a (x ++ w) = seqProb a x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_words_succ, ← ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [← List.append_assoc]
    exact sum_seqProb_append_singleton hpos (x ++ w)

end Words

/-! ## Part II. Two outcomes: martingale convergence and the Beta law -/

section TwoOutcomes

open Set

variable {a : Bool → ℝ}

/-- The cylinder function of the precedence process on two outcomes. -/
noncomputable def polyaCyl (a : Bool → ℝ) (x : List Bool) : ℝ≥0∞ := ENNReal.ofReal (seqProb a x)

/-- The law of the precedence process on infinite two-outcome sequences. -/
noncomputable def polyaMeasure (a : Bool → ℝ) : Measure Tape := seqMeasure (polyaCyl a)

section Measure

variable (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j)
include ha hpos

theorem polyaCyl_add (x : List Bool) :
    polyaCyl a (x ++ [false]) + polyaCyl a (x ++ [true]) = polyaCyl a x := by
  rw [polyaCyl, polyaCyl, polyaCyl, ← ENNReal.ofReal_add (seqProb_nonneg ha _) (seqProb_nonneg ha _),
    ← sum_seqProb_append_singleton hpos x, Fintype.sum_bool, add_comm]

omit ha hpos in
theorem polyaCyl_nil : polyaCyl a [] = 1 := by simp [polyaCyl, seqProb, seqProbFrom]

theorem polyaMeasure_cyl (x : List Bool) :
    polyaMeasure a (cyl x) = ENNReal.ofReal (seqProb a x) :=
  seqMeasure_cyl (by rw [polyaCyl_nil]; exact ENNReal.one_ne_top) (polyaCyl_add ha hpos) x

omit ha hpos in
instance isProbabilityMeasure_polyaMeasure : IsProbabilityMeasure (polyaMeasure a) :=
  isProbabilityMeasure_seqMeasure polyaCyl_nil

theorem polyaMeasure_real_cyl (x : List Bool) : (polyaMeasure a).real (cyl x) = seqProb a x := by
  rw [measureReal_def, polyaMeasure_cyl ha hpos, ENNReal.toReal_ofReal (seqProb_nonneg ha x)]

end Measure

/-- The predictive probability `Zₙ` that the next outcome is `true`, after the first `n`. -/
noncomputable def polyaFreq (a : Bool → ℝ) (n : ℕ) (ω : Tape) : ℝ := predictive a (ω.take n) true

/-- The almost-sure limit of `Zₙ`. -/
noncomputable def polyaLimit (a : Bool → ℝ) : Tape → ℝ :=
  prefixFiltration.limitProcess (polyaFreq a) (polyaMeasure a)

section Martingale

variable (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j)
include ha hpos

open Classical in
/-- Integrals of a function of the first `n + 1` outcomes, as a sum over the first `n` and the
next one, against the urn's probabilities. -/
theorem integral_succ_eq_sum (G : List Bool → ℝ) (n : ℕ) (S : Set (List Bool)) :
    ∫ ω in {ω : Tape | ω.take n ∈ S}, G (ω.take (n + 1)) ∂(polyaMeasure a) =
      ∑ w ∈ words Bool n, if w ∈ S then
        (G (w ++ [false]) * predictive a w false + G (w ++ [true]) * predictive a w true) *
          seqProb a w else 0 := by
  classical
  have hs : {ω : Tape | ω.take n ∈ S} =
      {ω : Tape | ω.take (n + 1) ∈ {y : List Bool | y.take n ∈ S}} := by
    ext ω; simp [Tape.take_take ω (Nat.le_succ n)]
  rw [hs, setIntegral_comp_take, sum_words_bool_succ]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hlen : w.length = n := mem_words.1 hw
  have htake : ∀ b : Bool, (w ++ [b]).take n = w := fun b => by
    rw [← hlen]; exact List.take_left
  simp only [Set.mem_ofPred_eq, htake, polyaMeasure_real_cyl ha hpos, seqProb_append_singleton]
  split_ifs <;> ring

/-- The martingale step: `∫ₛ Zₙ = ∫ₛ Zₙ₊₁` on events about the first `n` outcomes. -/
theorem setIntegral_polyaFreq_succ (n : ℕ) (S : Set (List Bool)) :
    ∫ ω in {ω : Tape | ω.take n ∈ S}, polyaFreq a n ω ∂(polyaMeasure a) =
      ∫ ω in {ω : Tape | ω.take n ∈ S}, polyaFreq a (n + 1) ω ∂(polyaMeasure a) := by
  classical
  unfold polyaFreq
  have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true) n S
  rw [h, setIntegral_comp_take (fun x => predictive a x true)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [polyaMeasure_real_cyl ha hpos]
  have := sum_predictive_append_mul hpos w true
  rw [Fintype.sum_bool] at this
  have e : predictive a (w ++ [false]) true * predictive a w false +
      predictive a (w ++ [true]) true * predictive a w true = predictive a w true := by linarith
  split_ifs
  · rw [e]
  · rfl

/-- **The predictive probabilities form a martingale.** -/
theorem polyaFreq_martingale : Martingale (polyaFreq a) prefixFiltration (polyaMeasure a) := by
  refine martingale_of_setIntegral_eq_succ
    (fun n => stronglyMeasurable_prefixFiltration_comp_take (fun x => predictive a x true) n)
    (fun n => integrable_comp_take _ (fun x => predictive a x true) n) ?_
  intro n s hs
  obtain ⟨S, rfl⟩ := measurableSet_prefixFiltration_iff.1 hs
  exact setIntegral_polyaFreq_succ ha hpos n S

theorem polyaFreq_mem_Icc (n : ℕ) (ω : Tape) : polyaFreq a n ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨predictive_nonneg ha _ _, predictive_le_one ha hpos _ _⟩

/-- **Almost-sure convergence.** `Zₙ` converges almost surely to `Z∞ ∈ [0, 1]`. -/
theorem ae_tendsto_polyaLimit :
    ∀ᵐ ω ∂(polyaMeasure a), Tendsto (fun n => polyaFreq a n ω) atTop (𝓝 (polyaLimit a ω)) ∧
      polyaLimit a ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hbdd : ⨆ n, eLpNorm (polyaFreq a n) 1 (polyaMeasure a) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.one_lt_top)
    refine (eLpNorm_le_of_ae_bound
      ((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable
      (C := 1) (ae_of_all _ fun ω => ?_)).trans (by simp)
    have h := polyaFreq_mem_Icc ha hpos n ω
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  filter_upwards [(polyaFreq_martingale ha hpos).submartingale.ae_tendsto_limitProcess hbdd]
    with ω hω
  exact ⟨hω, isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n =>
    polyaFreq_mem_Icc ha hpos n ω)⟩

theorem integral_polyaFreq (n : ℕ) :
    ∫ ω, polyaFreq a n ω ∂(polyaMeasure a) = a true / ∑ j, a j := by
  induction n with
  | zero => simp [polyaFreq, predictive, Tape.take, probReal_univ]
  | succ n ih =>
    rw [← ih]
    have h := setIntegral_polyaFreq_succ ha hpos n Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at h
    exact h.symm

/-- The second moment of `Zₙ` is nondecreasing (conditional Jensen, by hand). -/
theorem integral_sq_polyaFreq_le_succ (n : ℕ) :
    ∫ ω, polyaFreq a n ω ^ 2 ∂(polyaMeasure a) ≤
      ∫ ω, polyaFreq a (n + 1) ω ^ 2 ∂(polyaMeasure a) := by
  classical
  have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true ^ 2) n Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, ite_true] at h
  unfold polyaFreq
  rw [h, integral_comp_take (fun x => predictive a x true ^ 2) n]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [polyaMeasure_real_cyl ha hpos]
  refine mul_le_mul_of_nonneg_right ?_ (seqProb_nonneg ha w)
  have hm := sum_predictive_append_mul hpos w true
  have hs := sum_predictive hpos w
  rw [Fintype.sum_bool] at hm hs
  have hpf := predictive_nonneg ha w false
  have hpt := predictive_nonneg ha w true
  set pt := predictive a w true
  set pf := predictive a w false
  set zt := predictive a (w ++ [true]) true
  set zf := predictive a (w ++ [false]) true
  have key : zf ^ 2 * pf + zt ^ 2 * pt - (zt * pt + zf * pf) ^ 2 = pf * pt * (zt - zf) ^ 2 := by
    have : pf = 1 - pt := by linarith
    rw [this]; ring
  have hsq : pt ^ 2 = (zt * pt + zf * pf) ^ 2 := by rw [hm]
  nlinarith [mul_nonneg (mul_nonneg hpf hpt) (sq_nonneg (zt - zf))]

omit ha in
/-- One step of the urn raises the conditional second moment by the conditional variance
`z (1 - z) / (∑ a + n + 1)²`. -/
theorem sq_step (w : List Bool) :
    predictive a (w ++ [false]) true ^ 2 * predictive a w false +
        predictive a (w ++ [true]) true ^ 2 * predictive a w true =
      predictive a w true ^ 2 +
        (predictive a w true - predictive a w true ^ 2) / (∑ j, a j + w.length + 1) ^ 2 := by
  have hs := sum_predictive hpos w
  rw [Fintype.sum_bool] at hs
  have hpf : predictive a w false = 1 - predictive a w true := by linarith
  rw [hpf]
  set S := ∑ j, a j + (w.length : ℝ) with hS
  have hS0 : 0 < S := by positivity
  have hzt : predictive a (w ++ [true]) true = (a true + w.count true + 1) / (S + 1) := by
    simp [predictive, List.count_append, hS]; ring_nf
  have hzf : predictive a (w ++ [false]) true = (a true + w.count true) / (S + 1) := by
    simp [predictive, List.count_append, hS]; ring_nf
  have hpt : predictive a w true = (a true + w.count true) / S := by simp [predictive, hS]
  rw [hzt, hzf, hpt]
  field_simp
  ring

/-- The exact second moment: `E Zₙ² = μ - μ (1 - μ) T (T + n + 1) / ((T + 1)(T + n))` with
`T = ∑ a`, `μ = a true / T`. -/
theorem integral_sq_polyaFreq (n : ℕ) :
    ∫ ω, polyaFreq a n ω ^ 2 ∂(polyaMeasure a) =
      (a true / ∑ j, a j) - (a true / ∑ j, a j) * (1 - a true / ∑ j, a j) *
        ((∑ j, a j) * ((∑ j, a j) + n + 1) / (((∑ j, a j) + 1) * ((∑ j, a j) + n))) := by
  classical
  set T := ∑ j, a j with hT
  set μ := a true / T with hμ
  have hT0 : 0 < T := hpos
  induction n with
  | zero =>
    simp only [polyaFreq, Tape.take, List.ofFn_zero, integral_const, probReal_univ, smul_eq_mul,
      one_mul, Nat.cast_zero, add_zero]
    simp only [predictive, List.count_nil, List.length_nil, Nat.cast_zero, add_zero, ← hT, ← hμ]
    field_simp
    ring
  | succ n ih =>
    have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true ^ 2) n Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, ite_true] at h
    have hstep : ∀ w ∈ words Bool n,
        (predictive a (w ++ [false]) true ^ 2 * predictive a w false +
          predictive a (w ++ [true]) true ^ 2 * predictive a w true) * seqProb a w =
        predictive a w true ^ 2 * seqProb a w +
          (predictive a w true * seqProb a w - predictive a w true ^ 2 * seqProb a w) /
            (T + n + 1) ^ 2 := by
      intro w hw
      rw [sq_step hpos w, mem_words.1 hw]
      ring
    have hm1 := integral_polyaFreq ha hpos n
    have hm2 := ih
    unfold polyaFreq at hm1 hm2 ⊢
    rw [integral_comp_take (fun x => predictive a x true) n] at hm1
    rw [integral_comp_take (fun x => predictive a x true ^ 2) n] at hm2
    simp only [polyaMeasure_real_cyl ha hpos] at hm1 hm2
    rw [← hT, ← hμ] at hm1
    rw [h, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_sub_distrib, hm1, hm2]
    push_cast
    have h1 : (0 : ℝ) < T + n := by positivity
    field_simp
    ring

end Martingale

section Limit

variable (ht : 0 < a true) (hf : 0 < a false)
include ht hf

private theorem ha_of : ∀ k, 0 ≤ a k := fun k => by cases k <;> [exact hf.le; exact ht.le]

private theorem hpos_of : 0 < ∑ j, a j := by rw [Fintype.sum_bool]; linarith

/-- The first step strictly raises the second moment. -/
theorem sq_integral_lt_integral_sq_polyaFreq_one :
    (a true / ∑ j, a j) ^ 2 < ∫ ω, polyaFreq a 1 ω ^ 2 ∂(polyaMeasure a) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  classical
  have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true ^ 2) 0 Set.univ
  have hw0 : words Bool 0 = {[]} := by
    ext x; simp
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, ite_true, hw0,
    Finset.sum_singleton, List.nil_append] at h
  unfold polyaFreq
  rw [h]
  have hT : a true + a false = ∑ j, a j := by rw [Fintype.sum_bool]
  simp only [seqProb, seqProbFrom, mul_one, predictive, List.count_nil, List.length_nil,
    Nat.cast_zero, add_zero, List.count_singleton, List.length_singleton, Nat.cast_one,
    ← hT]
  simp only [beq_self_eq_true, ite_true, show (false == true) = false from rfl,
    Bool.false_eq_true, ite_false, Nat.cast_one, Nat.cast_zero, add_zero]
  have hT0 : 0 < a true + a false := by linarith
  rw [← sub_pos]
  have : (a true / (a true + a false + 1)) ^ 2 * (a false / (a true + a false)) +
      ((a true + 1) / (a true + a false + 1)) ^ 2 * (a true / (a true + a false)) -
      (a true / (a true + a false)) ^ 2 =
      a true * a false / ((a true + a false) ^ 2 * (a true + a false + 1) ^ 2) := by
    field_simp
    ring
  rw [this]
  positivity

/-- `E Z∞ = a true / ∑ a`. -/
theorem integral_polyaLimit :
    ∫ ω, polyaLimit a ω ∂(polyaMeasure a) = a true / ∑ j, a j := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := polyaFreq_mem_Icc ha hpos n ω
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.1)
  simp_rw [integral_polyaFreq ha hpos] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- `E Z∞² > (E Z∞)²`. -/
theorem sq_integral_lt_integral_sq_polyaLimit :
    (a true / ∑ j, a j) ^ 2 < ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable.pow 2))
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := polyaFreq_mem_Icc ha hpos n ω
      simp only [Pi.pow_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [h.1, h.2])
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.1.pow 2)
  have hmono : Monotone fun n => ∫ ω, polyaFreq a (n + 1) ω ^ 2 ∂(polyaMeasure a) :=
    monotone_nat_of_le_succ fun n => integral_sq_polyaFreq_le_succ ha hpos (n + 1)
  have hge : ∫ ω, polyaFreq a 1 ω ^ 2 ∂(polyaMeasure a) ≤
      ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) :=
    ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 hlim)
      (Eventually.of_forall fun n => hmono (Nat.zero_le n))
  exact (sq_integral_lt_integral_sq_polyaFreq_one ht hf).trans_le hge

/-- **Lock-in to a random law.** When both outcomes have a positive reservoir, the limiting
probability of `true` is not almost surely equal to any constant: different runs of the
precedence process settle on different laws. -/
theorem polyaLimit_not_ae_const (c : ℝ) :
    ¬ (polyaLimit a =ᵐ[polyaMeasure a] fun _ => c) := by
  intro hc
  have h1 := integral_polyaLimit ht hf
  have h2 := sq_integral_lt_integral_sq_polyaLimit ht hf
  rw [integral_congr_ae hc] at h1
  have hc2 : (fun ω => polyaLimit a ω ^ 2) =ᵐ[polyaMeasure a] fun _ => c ^ 2 :=
    hc.mono fun ω h => by simp [h]
  rw [integral_congr_ae hc2] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1 h2
  rw [← h1] at h2
  exact lt_irrefl _ h2

/-- **The exact spread of the random limit**: `Var Z∞ = μ (1 - μ) / (∑ a + 1)` with
`μ = a true / ∑ a`. A larger reservoir ("if that ensemble is large enough") concentrates the
limit law near `μ`, but for every finite reservoir it stays random. -/
theorem variance_polyaLimit :
    ∫ ω, (polyaLimit a ω - a true / ∑ j, a j) ^ 2 ∂(polyaMeasure a) =
      (a true / ∑ j, a j) * (1 - a true / ∑ j, a j) / ((∑ j, a j) + 1) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  set T := ∑ j, a j with hT
  set μ := a true / T with hμ
  have hT0 : 0 < T := hpos
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable.pow 2))
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := polyaFreq_mem_Icc ha hpos n ω
      simp only [Pi.pow_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [h.1, h.2])
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.1.pow 2)
  simp only [Pi.pow_apply] at hlim
  simp_rw [integral_sq_polyaFreq ha hpos, ← hT, ← hμ] at hlim
  have hrat : Tendsto (fun n : ℕ => T * (T + n + 1) / ((T + 1) * (T + n))) atTop
      (𝓝 (T / (T + 1))) := by
    have hev : ∀ n : ℕ, T * (T + n + 1) / ((T + 1) * (T + n)) =
        T / (T + 1) * (1 + 1 / (T + n)) := fun n => by
      have : (0 : ℝ) < T + n := by positivity
      field_simp
    simp_rw [hev]
    have h0 : Tendsto (fun n : ℕ => 1 / (T + (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa using (h0.const_add 1).const_mul (T / (T + 1))
  have hlim2 := (hrat.const_mul (μ * (1 - μ))).const_sub μ
  have hsq : ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) = μ - μ * (1 - μ) * (T / (T + 1)) :=
    tendsto_nhds_unique hlim (by simpa [mul_assoc] using hlim2)
  have hint : Integrable (polyaLimit a) (polyaMeasure a) := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Filtration.stronglyMeasurable_limitProcess.mono
        (iSup_le fun n => prefixFiltration.le n)).aestronglyMeasurable
    · filter_upwards [ae_tendsto_polyaLimit ha hpos] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]; exact h.2.2
  have hint2 : Integrable (fun ω => polyaLimit a ω ^ 2) (polyaMeasure a) := by
    refine Integrable.of_bound (C := 1) (hint.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_tendsto_polyaLimit ha hpos] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [h.2.1, h.2.2]
  have hexp : ∀ ω, (polyaLimit a ω - μ) ^ 2 = polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω + μ ^ 2 :=
    fun ω => by ring
  simp_rw [hexp]
  have e1 : ∫ ω, (polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω + μ ^ 2) ∂(polyaMeasure a) =
      ∫ ω, (polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω) ∂(polyaMeasure a) +
        ∫ _, μ ^ 2 ∂(polyaMeasure a) :=
    integral_add (hint2.sub (hint.const_mul _)) (integrable_const _)
  have e2 : ∫ ω, (polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω) ∂(polyaMeasure a) =
      ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) -
        ∫ ω, 2 * μ * polyaLimit a ω ∂(polyaMeasure a) :=
    integral_sub hint2 (hint.const_mul _)
  rw [e1, e2, integral_const_mul, hsq, integral_polyaLimit ht hf, integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← hT, ← hμ]
  field_simp
  ring

end Limit

/-- The empirical frequency of `true` and the predictive probability `Zₙ` merge on every
sequence, so the empirical frequencies converge wherever `Zₙ` does. -/
theorem tendsto_freq_sub_polyaFreq (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (ω : Tape) :
    Tendsto (fun n : ℕ => ((ω.take n).count true : ℝ) / n - polyaFreq a n ω) atTop (𝓝 0) := by
  set T := ∑ j, a j
  have hbound : ∀ n : ℕ, 0 < n →
      |((ω.take n).count true : ℝ) / n - polyaFreq a n ω| ≤ (T + a true) / (T + n) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hc0 : (0 : ℝ) ≤ (ω.take n).count true := by positivity
    have hcn : ((ω.take n).count true : ℝ) ≤ n := by
      have := List.count_le_length (a := true) (l := ω.take n)
      rw [Tape.length_take] at this; exact_mod_cast this
    have hat := ha true
    set c : ℝ := ((ω.take n).count true : ℝ)
    have hZ : polyaFreq a n ω = (a true + c) / (T + n) := by
      simp [polyaFreq, predictive, Tape.length_take, T, c]
    have hden : 0 < (n : ℝ) * (T + n) := mul_pos hnpos (by linarith)
    have heq : c / n - (a true + c) / (T + n) = (c * T - n * a true) / (n * (T + n)) := by
      field_simp
      ring
    have habs : |c * T - n * a true| ≤ n * (T + a true) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hc0 hat, mul_nonneg (le_of_lt hpos) hc0,
        mul_nonneg hnpos.le hat, mul_nonneg hnpos.le hpos.le]
    rw [hZ, heq, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by linarith)]
    calc |c * T - n * a true| * (T + n) ≤ n * (T + a true) * (T + n) :=
          mul_le_mul_of_nonneg_right habs (by linarith)
      _ = (T + a true) * (n * (T + n)) := by ring
  have hlim : Tendsto (fun n : ℕ => (T + a true) / (T + n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => T + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop _
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]; exact hbound n hn


/-! ### All moments of the limit -/

/-- The probability that the next `k` outcomes are all `true`, given the first `n`. -/
noncomputable def runTrue (a : Bool → ℝ) (k n : ℕ) (ω : Tape) : ℝ :=
  seqProbFrom a (ω.take n) (List.replicate k true)

theorem integral_runTrue (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (k n : ℕ) :
    ∫ ω, runTrue a k n ω ∂(polyaMeasure a) = seqProb a (List.replicate k true) := by
  unfold runTrue
  rw [integral_comp_take (fun w => seqProbFrom a w (List.replicate k true)) n]
  simp_rw [polyaMeasure_real_cyl ha hpos]
  calc ∑ w ∈ words Bool n, seqProbFrom a w (List.replicate k true) * seqProb a w
      = ∑ w ∈ words Bool n, seqProb a (List.replicate k true ++ w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← seqProb_perm hpos List.perm_append_comm, seqProb_append, mul_comm]
    _ = _ := sum_words_seqProb_append hpos _ n

theorem runTrue_eq (hpos : 0 < ∑ j, a j) (k n : ℕ) (ω : Tape) :
    runTrue a k n ω = ∏ i ∈ Finset.range k,
      (a true + (ω.take n).count true + i) / (∑ j, a j + n + i) := by
  rw [runTrue, seqProbFrom_eq hpos, Fintype.prod_bool, List.count_replicate_self,
    List.count_replicate, List.length_replicate, Tape.length_take]
  simp only [show (true == false) = false from rfl, Bool.false_eq_true, ite_false,
    rising, Finset.prod_div_distrib]
  simp [add_assoc]

/-- The conditional probability of a run of `k` trues tends to `Z∞ ^ k`. -/
theorem tendsto_runTrue (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (k : ℕ) {ω : Tape} {z : ℝ}
    (hz : Tendsto (fun n => polyaFreq a n ω) atTop (𝓝 z)) :
    Tendsto (fun n => runTrue a k n ω) atTop (𝓝 (z ^ k)) := by
  set T := ∑ j, a j
  simp_rw [runTrue_eq hpos]
  rw [show z ^ k = ∏ _i ∈ Finset.range k, z by simp]
  refine tendsto_finsetProd _ fun i _ => ?_
  have hbound : ∀ n : ℕ, |(a true + (ω.take n).count true + i) / (T + n + i) -
      polyaFreq a n ω| ≤ i / (T + n) := by
    intro n
    have hTn : 0 < T + n := by positivity
    have hZ := polyaFreq_mem_Icc ha hpos n ω
    set Z := polyaFreq a n ω with hZdef
    have hc : a true + (ω.take n).count true = Z * (T + n) := by
      rw [hZdef]; simp only [polyaFreq, predictive, Tape.length_take]
      change _ = _ / (T + n) * (T + n)
      rw [div_mul_cancel₀ _ hTn.ne']
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have heq : (a true + (ω.take n).count true + i) / (T + n + i) - Z =
        i * (1 - Z) / (T + n + i) := by
      rw [hc]; field_simp; ring
    rw [heq, abs_of_nonneg (by have := hZ.2; positivity)]
    calc i * (1 - Z) / (T + n + i) ≤ i * 1 / (T + n + i) := by
          gcongr; linarith [hZ.1]
      _ ≤ i / (T + n) := by
          rw [mul_one]; exact div_le_div_of_nonneg_left hi hTn (by linarith)
  have herr : Tendsto (fun n : ℕ => (a true + (ω.take n).count true + i) / (T + n + i) -
      polyaFreq a n ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hbound n) ?_
    exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  have := herr.add hz
  simp only [sub_add_cancel, zero_add] at this
  exact this


theorem seqProb_replicate_true (hpos : 0 < ∑ j, a j) (k : ℕ) :
    seqProb a (List.replicate k true) = rising (a true) k / rising (∑ j, a j) k := by
  rw [seqProb, seqProbFrom_eq hpos, Fintype.prod_bool, List.count_replicate_self,
    List.count_replicate, List.length_replicate]
  simp

theorem stronglyMeasurable_polyaLimit : StronglyMeasurable (polyaLimit a) :=
  Filtration.stronglyMeasurable_limitProcess.mono (iSup_le fun n => prefixFiltration.le n)

/-- **The moments of the limit.** `E Z∞ᵏ = a⁽ᵏ⁾ / T⁽ᵏ⁾` (rising factorials), the moments of
`Beta(a true, a false)`. -/
theorem integral_polyaLimit_pow (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (k : ℕ) :
    ∫ ω, polyaLimit a ω ^ k ∂(polyaMeasure a) = rising (a true) k / rising (∑ j, a j) k := by
  have hlim := tendsto_integral_of_dominated_convergence (F := fun n => runTrue a k n)
    (fun _ => (1 : ℝ))
    (fun n => (measurable_comp_take (fun w => seqProbFrom a w (List.replicate k true))
      n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, runTrue, abs_of_nonneg (seqProbFrom_nonneg ha _ _)]
      exact seqProbFrom_le_one ha hpos _ _)
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => tendsto_runTrue ha hpos k h.1)
  simp_rw [integral_runTrue ha hpos] at hlim
  rw [← seqProb_replicate_true hpos]
  exact tendsto_nhds_unique hlim tendsto_const_nhds


/-! ### The Beta law -/

section Beta

open ProbabilityTheory Polynomial

theorem Gamma_add_nat {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = rising x k * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    simp only [rising, Finset.prod_range_succ]
    ring

theorem beta_add_nat_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ProbabilityTheory.beta (α + k) β / ProbabilityTheory.beta α β =
      rising α k / rising (α + β) k := by
  have h1 : α + k + β = (α + β) + k := by ring
  have hG1 := Real.Gamma_pos_of_pos hα
  have hG2 := Real.Gamma_pos_of_pos hβ
  have hG3 := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have hr1 := rising_pos hα k
  have hr2 := rising_pos (add_pos hα hβ) k
  simp only [ProbabilityTheory.beta]
  rw [h1, Gamma_add_nat hα, Gamma_add_nat (add_pos hα hβ)]
  field_simp

theorem ae_mem_Ioo_betaMeasure (α β : ℝ) : ∀ᵐ x ∂(betaMeasure α β), x ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure α β (Ioo 0 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ (measurableSet_Ioo.compl)]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun x hx => ?_
  simp only [mem_compl_iff, mem_Ioo] at hx
  rw [betaPDF_eq, ite_eq_right hx, ENNReal.ofReal_zero]; rfl

theorem measurable_betaPDF (α β : ℝ) : Measurable (betaPDF α β) :=
  (measurable_betaPDFReal α β).ennreal_ofReal

/-- The moments of `Beta(α, β)`: `∫ xᵏ = α⁽ᵏ⁾ / (α + β)⁽ᵏ⁾`. -/
theorem integral_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, x ^ k ∂(betaMeasure α β) = rising α k / rising (α + β) k := by
  have hsupp := ae_mem_Ioo_betaMeasure α β
  rw [integral_eq_lintegral_of_nonneg_ae (hsupp.mono fun x hx => pow_nonneg hx.1.le k)
    (continuous_pow k).aestronglyMeasurable]
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_betaPDF α β)
    (by fun_prop)]
  have hB := ProbabilityTheory.beta_pos hα hβ
  have hB' := ProbabilityTheory.beta_pos (by positivity : 0 < α + k) hβ
  have hpt : ∀ x : ℝ, (betaPDF α β * fun x => ENNReal.ofReal (x ^ k)) x =
      ENNReal.ofReal (ProbabilityTheory.beta (α + k) β / ProbabilityTheory.beta α β) *
        betaPDF (α + k) β x := by
    intro x
    simp only [Pi.mul_apply, betaPDF_eq]
    split_ifs with hx
    · rw [← ENNReal.ofReal_mul (by have := hx.1; have := hx.2; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show α + k - 1 = (α - 1) + k by ring, Real.rpow_add_natCast hx.1.ne']
      field_simp
    · simp
  simp_rw [hpt]
  rw [lintegral_const_mul _ (measurable_betaPDF _ _),
    lintegral_betaPDF_eq_one (by positivity) hβ, mul_one, ENNReal.toReal_ofReal (by positivity),
    beta_add_nat_div hα hβ]

/-- **Moment determinacy on `[0, 1]`** (Hausdorff): two probability measures on `ℝ` carried by
`[0, 1]` with the same moments are equal. Weierstrass approximation reduces bounded continuous
test functions to polynomials. -/
theorem ext_of_forall_integral_pow_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1) (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) :
    μ = ν := by
  have hint : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) →
      ∀ p : ℝ[X], Integrable (fun x => p.eval x) ρ := by
    intro ρ _ hρ p
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      (Polynomial.continuous p).continuousOn
    exact Integrable.of_bound p.continuous.aestronglyMeasurable C (hρ.mono fun x hx => hC x hx)
  have hpow : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) →
      ∀ i : ℕ, Integrable (fun x : ℝ => x ^ i) ρ := fun ρ _ hρ i => by
    simpa using hint ρ hρ (X ^ i)
  have hpoly : ∀ p : ℝ[X], ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := by
    intro p
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => (hpow μ hμ i).const_mul _,
      integral_finsetSum _ fun i _ => (hpow ν hν i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, h i]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε / 2) (by positivity)
  have hclose : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) →
      |∫ x, f x ∂ρ - ∫ x, p.eval x ∂ρ| ≤ ε / 2 := by
    intro ρ _ hρ
    rw [← integral_sub (f.integrable ρ) (hint ρ hρ p)]
    have := norm_integral_le_of_norm_le_const (μ := ρ) (C := ε / 2)
      (f := fun x => f x - p.eval x)
      (hρ.mono fun x hx => by rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp x hx).le)
    simpa using this
  have h1 := hclose μ hμ
  have h2 := hclose ν hν
  rw [hpoly p] at h1
  rw [Real.dist_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Beta

/-- **The limit law of the precedence urn is `Beta(a true, a false)`.** -/
theorem map_polyaLimit (ht : 0 < a true) (hf : 0 < a false) :
    (polyaMeasure a).map (polyaLimit a) = ProbabilityTheory.betaMeasure (a true) (a false) := by
  have ha : ∀ k, 0 ≤ a k := fun k => by cases k <;> [exact hf.le; exact ht.le]
  have hpos : 0 < ∑ j, a j := by rw [Fintype.sum_bool]; linarith
  have hm : AEMeasurable (polyaLimit a) (polyaMeasure a) :=
    stronglyMeasurable_polyaLimit.measurable.aemeasurable
  have := ProbabilityTheory.isProbabilityMeasureBeta ht hf
  refine ext_of_forall_integral_pow_eq ?_ ?_ fun k => ?_
  · exact (ae_map_iff hm measurableSet_Icc).2
      ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.2)
  · exact (ae_mem_Ioo_betaMeasure _ _).mono fun x hx => Ioo_subset_Icc_self hx
  · rw [integral_map hm (continuous_pow k).aestronglyMeasurable, integral_polyaLimit_pow ha hpos,
      integral_pow_betaMeasure ht hf, Fintype.sum_bool]


end TwoOutcomes

/-! ## Part III. Finitely many outcomes -/

section Finite

open Set

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]

/-- The first `n` outcomes of a sequence. -/
def takeSeq (ω : ℕ → Ω) (n : ℕ) : List Ω := List.ofFn fun i : Fin n => ω i

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
@[simp] theorem length_takeSeq (ω : ℕ → Ω) (n : ℕ) : (takeSeq ω n).length = n := by
  simp [takeSeq]

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem takeSeq_succ (ω : ℕ → Ω) (n : ℕ) : takeSeq ω (n + 1) = takeSeq ω n ++ [ω n] := by
  rw [takeSeq, List.ofFn_succ', List.concat_eq_append]; rfl

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem takeSeq_eq_iff {ω : ℕ → Ω} {x : List Ω} :
    takeSeq ω x.length = x ↔ ∀ i : Fin x.length, ω i = x[i] := by
  rw [List.ext_getElem_iff]
  simp [takeSeq, Fin.forall_iff]


/-- The sequences that begin with `x`. -/
def seqCyl (x : List Ω) : Set (ℕ → Ω) := {ω | takeSeq ω x.length = x}

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem measurableSet_seqCyl (x : List Ω) : MeasurableSet (seqCyl x) := by
  have : seqCyl x = ⋂ i : Fin x.length, (fun ω : ℕ → Ω => ω i) ⁻¹' {x[i]} := by
    ext ω; simp [seqCyl, takeSeq_eq_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem mem_seqCyl_append_singleton {ω : ℕ → Ω} {x : List Ω} {b : Ω} :
    ω ∈ seqCyl (x ++ [b]) ↔ ω ∈ seqCyl x ∧ ω x.length = b := by
  simp only [seqCyl, Set.mem_ofPred_eq, List.length_append, List.length_singleton, takeSeq_succ]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

variable (a : Ω → ℝ)

open Classical in
/-- The law of the next outcome after history `h`, `k ↦ predictive a h k` (a Dirac mass when
the reservoir is not admissible, to keep the definition total). -/
noncomputable def urnDist (h : List Ω) : Measure Ω :=
  if (∀ k, 0 ≤ a k) ∧ 0 < ∑ j, a j then
    ∑ k, ENNReal.ofReal (predictive a h k) • Measure.dirac k
  else Measure.dirac (Classical.arbitrary Ω)

variable {a}

theorem urnDist_singleton (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (h : List Ω) (k : Ω) :
    urnDist a h {k} = ENNReal.ofReal (predictive a h k) := by
  rw [urnDist, ite_eq_left ⟨ha, hpos⟩, FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Set.indicator, hj]
  · simp

instance (h : List Ω) : IsProbabilityMeasure (urnDist a h) := by
  unfold urnDist
  split_ifs with hh
  · constructor
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => predictive_nonneg hh.1 h k),
      sum_predictive hh.2, ENNReal.ofReal_one]
  · infer_instance

variable (a) in
/-- Independent draws `u z ∼ urnDist a z`, one for every finite history `z`. -/
noncomputable def urnTree : Measure (List Ω → Ω) := Measure.infinitePi fun z => urnDist a z

/-- The first `n` outcomes of the path selected by `u`. -/
def urnPathPrefix (u : List Ω → Ω) : ℕ → List Ω
  | 0 => []
  | n + 1 => urnPathPrefix u n ++ [u (urnPathPrefix u n)]

/-- The path selected by `u`: after the history `z`, the next outcome is `u z`. -/
def urnPath (u : List Ω → Ω) : ℕ → Ω := fun n => u (urnPathPrefix u n)

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem takeSeq_urnPath (u : List Ω → Ω) (n : ℕ) : takeSeq (urnPath u) n = urnPathPrefix u n := by
  induction n with
  | zero => simp [takeSeq, urnPathPrefix]
  | succ n ih => rw [takeSeq_succ, ih, urnPathPrefix, urnPath]

variable (a) in
/-- **The precedence process on a finite outcome set**, as a law on infinite sequences. -/
noncomputable def urnMeasure : Measure (ℕ → Ω) := (urnTree a).map urnPath

instance : IsProbabilityMeasure (urnTree a) := by unfold urnTree; infer_instance

instance : IsProbabilityMeasure (urnMeasure a) := by unfold urnMeasure; infer_instance

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem mem_urnPath_preimage_append {u : List Ω → Ω} {x : List Ω} {b : Ω} :
    u ∈ urnPath ⁻¹' seqCyl (x ++ [b]) ↔ u ∈ urnPath ⁻¹' seqCyl x ∧ u x = b := by
  simp only [Set.mem_preimage, mem_seqCyl_append_singleton]
  refine and_congr_right fun h => ?_
  have hx : urnPathPrefix u x.length = x := (takeSeq_urnPath u _).symm.trans h
  rw [urnPath, hx]

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem measurableSet_urnPath_preimage (x : List Ω) :
    MeasurableSet (urnPath ⁻¹' seqCyl x : Set (List Ω → Ω)) := by
  induction x using List.reverseRecOn with
  | nil => simp [seqCyl, takeSeq]
  | append_singleton y b ih =>
    have : (urnPath ⁻¹' seqCyl (y ++ [b]) : Set (List Ω → Ω)) =
        urnPath ⁻¹' seqCyl y ∩ (fun u : List Ω → Ω => u y) ⁻¹' {b} := by
      ext u; exact mem_urnPath_preimage_append
    rw [this]
    exact ih.inter (measurable_pi_apply y (measurableSet_singleton b))

omit [DecidableEq Ω] [Nonempty Ω] in
theorem measurable_urnPath : Measurable (urnPath : (List Ω → Ω) → ℕ → Ω) := by
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun j => ?_
  have : (fun u : List Ω → Ω => urnPath u i) ⁻¹' {j} =
      ⋃ x ∈ {x : List Ω | x.length = i},
        urnPath ⁻¹' seqCyl x ∩ (fun u : List Ω → Ω => u x) ⁻¹' {j} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, exists_prop, seqCyl]
    constructor
    · intro h
      refine ⟨urnPathPrefix u i, ?_, ?_, ?_⟩
      · rw [← takeSeq_urnPath, length_takeSeq]
      · rw [← takeSeq_urnPath, length_takeSeq]
      · exact h
    · rintro ⟨x, rfl, hx, hu⟩
      rw [urnPath, ← takeSeq_urnPath, hx]
      exact hu
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ =>
    (measurableSet_urnPath_preimage x).inter (measurable_pi_apply x (measurableSet_singleton j))

theorem exists_box_urn (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (x : List Ω) :
    ∃ (s : Finset (List Ω)) (t : List Ω → Set Ω),
      (∀ z ∈ s, z.length < x.length) ∧ urnPath ⁻¹' seqCyl x = (s : Set (List Ω)).pi t ∧
        ∏ z ∈ s, urnDist a z (t z) = ENNReal.ofReal (seqProb a x) := by
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨∅, fun _ => Set.univ, by simp, by ext; simp [seqCyl, takeSeq],
      by simp [seqProb, seqProbFrom]⟩
  | append_singleton y b ih =>
    obtain ⟨s, t, hs, hbox, hprod⟩ := ih
    have hy : y ∉ s := fun h => lt_irrefl _ (hs y h)
    refine ⟨insert y s, Function.update t y {b}, fun z hz => ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Nat.lt_succ_self _
      · exact (hs z hz).trans (Nat.lt_succ_self _)
    · have hcongr : (s : Set (List Ω)).pi (Function.update t y {b}) = (s : Set _).pi t :=
        Set.pi_congr rfl fun z hz => Function.update_of_ne (fun h : z = y => hy (h ▸ hz)) _ _
      ext u
      rw [mem_urnPath_preimage_append, Finset.coe_insert, Set.insert_pi, hcongr, hbox]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.eval, Function.update_self,
        Set.mem_singleton_iff, and_comm]
    · have hcongr : ∏ z ∈ s, urnDist a z (Function.update t y {b} z) =
          ∏ z ∈ s, urnDist a z (t z) :=
        Finset.prod_congr rfl fun z hz => by
          rw [Function.update_of_ne (fun h : z = y => hy (h ▸ hz))]
      rw [Finset.prod_insert hy, Function.update_self, hcongr, hprod, urnDist_singleton ha hpos,
        ← ENNReal.ofReal_mul (predictive_nonneg ha y b), seqProb_append_singleton, mul_comm]

/-- **The cylinder probabilities of the finite-outcome precedence process are the urn's.** -/
theorem urnMeasure_seqCyl (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (x : List Ω) :
    urnMeasure a (seqCyl x) = ENNReal.ofReal (seqProb a x) := by
  rw [urnMeasure, Measure.map_apply measurable_urnPath (measurableSet_seqCyl x)]
  obtain ⟨s, t, -, hbox, hprod⟩ := exists_box_urn ha hpos x
  have := Measure.infinitePi_pi (μ := fun z : List Ω => urnDist a z) (s := s) (t := t)
    fun _ _ => MeasurableSet.of_discrete
  rw [hbox, urnTree, this]
  exact hprod


/-! #### Coarse-graining to "outcome `k` or not" -/

/-- The indicator sequence of outcome `k`. -/
def coarse (k : Ω) (ω : ℕ → Ω) : Tape := fun i => decide (ω i = k)

omit [Nonempty Ω] in
theorem measurable_coarse (k : Ω) : Measurable (coarse k : (ℕ → Ω) → Tape) :=
  measurable_pi_iff.2 fun i =>
    (Measurable.of_discrete (f := fun j : Ω => decide (j = k))).comp (measurable_pi_apply i)

omit [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem take_coarse (k : Ω) (ω : ℕ → Ω) (n : ℕ) :
    (coarse k ω).take n = (takeSeq ω n).map (fun j => decide (j = k)) := by
  simp [Tape.take, takeSeq, coarse, List.map_ofFn, Function.comp_def]

variable (a) in
/-- The two-outcome reservoir of "`k` or not `k`". -/
noncomputable def lump (k : Ω) : Bool → ℝ := fun b => if b then a k else ∑ j, a j - a k

omit [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem sum_lump (k : Ω) : ∑ b, lump a k b = ∑ j, a j := by
  simp [lump]

omit [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem lump_nonneg (ha : ∀ k, 0 ≤ a k) (k : Ω) : ∀ b, 0 ≤ lump a k b := by
  intro b
  cases b
  · simp only [lump, Bool.false_eq_true, ite_false, sub_nonneg]
    exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ k)
  · exact ha k

omit [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem count_map_decide (k : Ω) (w : List Ω) :
    (w.map fun j => decide (j = k)).count true = w.count k := by
  induction w with
  | nil => simp
  | cons j w ih =>
    by_cases hj : j = k
    · subst hj; simp [ih]
    · simp [ih, hj]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem predictive_lump_true (k : Ω) (w : List Ω) :
    predictive (lump a k) (w.map fun j => decide (j = k)) true = predictive a w k := by
  rw [predictive, predictive, sum_lump, count_map_decide, List.length_map]
  simp [lump]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem predictive_lump_false (hpos : 0 < ∑ j, a j) (k : Ω) (w : List Ω) :
    predictive (lump a k) (w.map fun j => decide (j = k)) false = 1 - predictive a w k := by
  have hs := sum_count_eq_length (w.map fun j => decide (j = k))
  rw [Fintype.sum_bool, count_map_decide, List.length_map] at hs
  rw [predictive, predictive, sum_lump, List.length_map]
  have : (0 : ℝ) < ∑ j, a j + w.length := by positivity
  simp only [lump, Bool.false_eq_true, ite_false]
  field_simp
  linarith

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- **Lumping.** Coarse-graining the precedence process to "`k` or not `k`" gives the
two-outcome precedence process with reservoir `(a k, ∑ a - a k)`. -/
theorem sum_words_seqProb_map (hpos : 0 < ∑ j, a j) (k : Ω) (x : List Bool) :
    ∑ w ∈ words Ω x.length,
        (if w.map (fun j => decide (j = k)) = x then seqProb a w else 0) =
      seqProb (lump a k) x := by
  induction x using List.reverseRecOn with
  | nil =>
    simp [seqProb, seqProbFrom]
  | append_singleton x c ih =>
    rw [List.length_append, List.length_singleton, sum_words_succ]
    have key : ∀ w ∈ words Ω x.length,
        ∑ j, (if (w ++ [j]).map (fun j => decide (j = k)) = x ++ [c] then
          seqProb a (w ++ [j]) else 0) =
        (if w.map (fun j => decide (j = k)) = x then seqProb a w else 0) *
          predictive (lump a k) x c := by
      intro w _
      by_cases hwx : w.map (fun j => decide (j = k)) = x
      · subst hwx
        rw [ite_eq_left rfl]
        simp only [List.map_append, List.map_singleton, List.append_cancel_left_eq,
          List.cons.injEq, and_true, seqProb_append_singleton]
        cases c
        · rw [predictive_lump_false hpos]
          have hX : ∀ j, (if decide (j = k) = false then seqProb a w * predictive a w j else 0) =
              seqProb a w * predictive a w j -
                if k = j then seqProb a w * predictive a w j else 0 := by
            intro j; by_cases hj : j = k
            · subst hj; simp
            · simp [hj, Ne.symm hj]
          simp_rw [hX]
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k),
            ← Finset.mul_sum, sum_predictive hpos]
          ring
        · rw [predictive_lump_true]
          simp [Finset.sum_ite_eq']
      · rw [ite_eq_right hwx, zero_mul]
        refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hwx ?_
        rw [List.map_append] at h
        exact (List.append_inj' h (by simp)).1
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ih, seqProb_append_singleton]

/-- The coarse-grained process is the two-outcome urn. -/
theorem map_coarse_urnMeasure (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (k : Ω) :
    (urnMeasure a).map (coarse k) = polyaMeasure (lump a k) := by
  have hpos' : 0 < ∑ b, lump a k b := by rw [sum_lump]; exact hpos
  refine measure_ext_of_cyl fun x => ?_
  rw [Measure.map_apply (measurable_coarse k) (measurableSet_cyl x),
    polyaMeasure_cyl (lump_nonneg ha k) hpos' x]
  have hpre : coarse k ⁻¹' cyl x = ⋃ w ∈ (words Ω x.length).filter
      (fun w => w.map (fun j => decide (j = k)) = x), seqCyl w := by
    ext ω
    simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, take_coarse, Set.mem_iUnion,
      Finset.mem_filter, mem_words, exists_prop, seqCyl]
    constructor
    · intro h
      exact ⟨takeSeq ω x.length, ⟨length_takeSeq _ _, h⟩, by rw [length_takeSeq]⟩
    · rintro ⟨w, ⟨hl, hw⟩, hω⟩
      rw [hl] at hω
      rw [hω, hw]
  rw [hpre, measure_biUnion_finset _ (fun w _ => measurableSet_seqCyl w)]
  · simp_rw [urnMeasure_seqCyl ha hpos]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => seqProb_nonneg ha w), Finset.sum_filter,
      sum_words_seqProb_map hpos k x]
  · intro w hw w' hw' hne
    simp only [Finset.coe_filter, mem_words, Set.mem_ofPred_eq] at hw hw'
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    simp only [seqCyl, Set.mem_ofPred_eq] at h1 h2
    rw [← h1, ← h2, hw.1, hw'.1]

variable (a) in
/-- The limiting frequency of outcome `k`. -/
noncomputable def urnLimit (k : Ω) (ω : ℕ → Ω) : ℝ := polyaLimit (lump a k) (coarse k ω)

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem predictive_takeSeq_eq (k : Ω) (ω : ℕ → Ω) (n : ℕ) :
    predictive a (takeSeq ω n) k = polyaFreq (lump a k) n (coarse k ω) := by
  rw [polyaFreq, take_coarse, predictive_lump_true]

/-- **Almost-sure convergence for finitely many outcomes.** Every predictive probability (and
so, by `tendsto_freq_sub_polyaFreq`, every empirical frequency) converges almost surely; the
limits lie in `[0, 1]` and sum to `1`. -/
theorem ae_tendsto_urnLimit (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) :
    ∀ᵐ ω ∂(urnMeasure a), (∀ k, Tendsto (fun n => predictive a (takeSeq ω n) k) atTop
      (𝓝 (urnLimit a k ω)) ∧ urnLimit a k ω ∈ Icc (0 : ℝ) 1) ∧ ∑ k, urnLimit a k ω = 1 := by
  have hpos' : ∀ k, 0 < ∑ b, lump a k b := fun k => by rw [sum_lump]; exact hpos
  have hall : ∀ᵐ ω ∂(urnMeasure a), ∀ k, Tendsto (fun n => predictive a (takeSeq ω n) k) atTop
      (𝓝 (urnLimit a k ω)) ∧ urnLimit a k ω ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have h := ae_tendsto_polyaLimit (lump_nonneg ha k) (hpos' k)
    rw [← map_coarse_urnMeasure ha hpos k] at h
    filter_upwards [ae_of_ae_map (measurable_coarse k).aemeasurable h] with ω hω
    simp_rw [predictive_takeSeq_eq]
    exact hω
  filter_upwards [hall] with ω hω
  refine ⟨hω, ?_⟩
  have hsum := tendsto_finsetSum (Finset.univ : Finset Ω) fun k _ => (hω k).1
  simp_rw [sum_predictive hpos] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- **The marginal limit laws are Beta** (the marginals of `Dirichlet(a)`):
the limiting frequency of outcome `k` has law `Beta(a k, ∑ a - a k)`. -/
theorem map_urnLimit (ha : ∀ k, 0 ≤ a k) (k : Ω) (hk : 0 < a k) (hk' : a k < ∑ j, a j) :
    (urnMeasure a).map (urnLimit a k) =
      ProbabilityTheory.betaMeasure (a k) (∑ j, a j - a k) := by
  have hpos : 0 < ∑ j, a j := hk.trans hk'
  have : urnLimit a k = polyaLimit (lump a k) ∘ coarse k := rfl
  rw [this, ← Measure.map_map stronglyMeasurable_polyaLimit.measurable (measurable_coarse k),
    map_coarse_urnMeasure ha hpos k,
    map_polyaLimit (a := lump a k) (by simpa [lump] using hk) (by simp [lump]; linarith)]
  simp [lump]

/-- `Beta(α, 0)` is not a probability law (Mathlib's normaliser `Γ(α)Γ(0)/Γ(α)` vanishes, so the
density is `0`). -/
theorem betaMeasure_zero_right (α : ℝ) : ProbabilityTheory.betaMeasure α 0 = 0 := by
  have hpdf : ProbabilityTheory.betaPDF α 0 = 0 := by
    funext x
    simp [ProbabilityTheory.betaPDF, ProbabilityTheory.betaPDFReal, ProbabilityTheory.beta,
      Real.Gamma_zero]
  simp [ProbabilityTheory.betaMeasure, hpdf]

/-- **Negative test for `map_urnLimit`**: the hypothesis `a k < ∑ a` cannot be dropped. If `k`
carries the whole reservoir the statement is false (the limit law is a probability measure,
`Beta(a k, 0)` is not). -/
theorem map_urnLimit_ne_of_eq_sum (k : Ω) (hk : a k = ∑ j, a j) :
    (urnMeasure a).map (urnLimit a k) ≠
      ProbabilityTheory.betaMeasure (a k) (∑ j, a j - a k) := by
  have hm : Measurable (urnLimit a k) :=
    stronglyMeasurable_polyaLimit.measurable.comp (measurable_coarse k)
  rw [← hk, sub_self, betaMeasure_zero_right]
  intro h
  have := congrArg (fun μ : MeasureTheory.Measure ℝ => μ Set.univ) h
  simp [Measure.map_apply hm MeasurableSet.univ] at this

/-! #### The joint law: Dirichlet moments -/

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem comp_takeSeq_eq_sum (G : List Ω → ℝ) (n : ℕ) (ω : ℕ → Ω) :
    G (takeSeq ω n) = ∑ w ∈ words Ω n, (seqCyl w).indicator (fun _ => G w) ω := by
  rw [Finset.sum_eq_single (takeSeq ω n)]
  · rw [Set.indicator_of_mem]; simp [seqCyl]
  · intro w hw hne
    rw [Set.indicator_of_notMem]
    simp only [seqCyl, Set.mem_ofPred_eq, mem_words.1 hw]
    exact fun h => hne h.symm
  · intro h; exact absurd (mem_words.2 (length_takeSeq ω n)) h

omit [Nonempty Ω] in
theorem measurable_comp_takeSeq (G : List Ω → ℝ) (n : ℕ) :
    Measurable fun ω : ℕ → Ω => G (takeSeq ω n) := by
  simp_rw [comp_takeSeq_eq_sum G n]
  exact Finset.measurable_sum _ fun w _ => measurable_const.indicator (measurableSet_seqCyl w)

theorem integral_comp_takeSeq (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (G : List Ω → ℝ)
    (n : ℕ) : ∫ ω, G (takeSeq ω n) ∂(urnMeasure a) = ∑ w ∈ words Ω n, G w * seqProb a w := by
  simp_rw [comp_takeSeq_eq_sum G n]
  rw [integral_finsetSum _ fun w _ => (integrable_const _).indicator (measurableSet_seqCyl w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_indicator_const _ (measurableSet_seqCyl w), measureReal_def,
    urnMeasure_seqCyl ha hpos, ENNReal.toReal_ofReal (seqProb_nonneg ha w), smul_eq_mul, mul_comm]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- The conditional probability of the continuation `xs`, rewritten in terms of the predictive
probabilities. -/
theorem seqProbFrom_takeSeq_eq (hpos : 0 < ∑ j, a j) (xs : List Ω) (ω : ℕ → Ω) (n : ℕ) :
    seqProbFrom a (takeSeq ω n) xs =
      (∏ k, ∏ i ∈ Finset.range (xs.count k),
          (predictive a (takeSeq ω n) k + i / (∑ j, a j + n))) /
        ∏ i ∈ Finset.range xs.length, (1 + i / (∑ j, a j + n)) := by
  set T := ∑ j, a j
  have hTn : 0 < T + n := by positivity
  have hM : ∑ k, xs.count k = xs.length := by exact_mod_cast sum_count_eq_length xs
  rw [seqProbFrom_eq hpos, length_takeSeq]
  have hnum : ∀ k, rising (a k + (takeSeq ω n).count k) (xs.count k) =
      (T + n) ^ xs.count k * ∏ i ∈ Finset.range (xs.count k),
        (predictive a (takeSeq ω n) k + i / (T + n)) := by
    intro k
    rw [rising,
      show (T + n) ^ xs.count k = ∏ _i ∈ Finset.range (xs.count k), (T + n) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [predictive, length_takeSeq]
    change _ = (T + n) * ((a k + _) / (T + n) + i / (T + n))
    field_simp
  have hden : rising (T + n) xs.length =
      (T + n) ^ xs.length * ∏ i ∈ Finset.range xs.length, (1 + i / (T + n)) := by
    rw [rising, show (T + n) ^ xs.length = ∏ _i ∈ Finset.range xs.length, (T + n) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.prod_congr rfl fun k _ => hnum k, hden, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hM]
  have : (T + n) ^ xs.length ≠ 0 := pow_ne_zero _ hTn.ne'
  rw [mul_div_mul_left _ _ this]

/-- **The joint law of the limiting frequencies has the Dirichlet moments.** For every finite
word `xs`, `E ∏ₖ Lₖ^{#k in xs} = ∏ₖ (a k)⁽ᵐᵏ⁾ / (∑ a)⁽ᵐ⁾`, `mₖ = #k in xs`, `m = |xs|`: the
moments of `Dirichlet(a)`. -/
theorem integral_prod_urnLimit_pow (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (xs : List Ω) :
    ∫ ω, ∏ k, urnLimit a k ω ^ xs.count k ∂(urnMeasure a) =
      (∏ k, rising (a k) (xs.count k)) / rising (∑ j, a j) xs.length := by
  set T := ∑ j, a j
  have hconv : ∀ᵐ ω ∂(urnMeasure a), Tendsto (fun n => seqProbFrom a (takeSeq ω n) xs) atTop
      (𝓝 (∏ k, urnLimit a k ω ^ xs.count k)) := by
    filter_upwards [ae_tendsto_urnLimit ha hpos] with ω hω
    simp_rw [seqProbFrom_takeSeq_eq hpos]
    have hz : Tendsto (fun n : ℕ => 1 / (T + n)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    have hnum : Tendsto (fun n : ℕ => ∏ k, ∏ i ∈ Finset.range (xs.count k),
        (predictive a (takeSeq ω n) k + i / (T + n))) atTop
        (𝓝 (∏ k, urnLimit a k ω ^ xs.count k)) := by
      simp_rw [show ∀ k, urnLimit a k ω ^ xs.count k =
        ∏ _i ∈ Finset.range (xs.count k), urnLimit a k ω by simp]
      refine tendsto_finsetProd _ fun k _ => tendsto_finsetProd _ fun i _ => ?_
      have := (hω.1 k).1.add (hz.const_mul (i : ℝ))
      simpa [div_eq_mul_inv] using this
    have hden : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range xs.length, (1 + i / (T + n))) atTop
        (𝓝 1) := by
      rw [show (1 : ℝ) = ∏ _i ∈ Finset.range xs.length, (1 : ℝ) by simp]
      refine tendsto_finsetProd _ fun i _ => ?_
      have := (hz.const_mul (i : ℝ)).const_add 1
      simpa [div_eq_mul_inv] using this
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h
    exact h
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun n ω => seqProbFrom a (takeSeq ω n) xs) (fun _ => (1 : ℝ))
    (fun n => (measurable_comp_takeSeq (fun w => seqProbFrom a w xs) n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (seqProbFrom_nonneg ha _ _)]
      exact seqProbFrom_le_one ha hpos _ _) hconv
  have hint : ∀ n, ∫ ω, seqProbFrom a (takeSeq ω n) xs ∂(urnMeasure a) = seqProb a xs := by
    intro n
    rw [integral_comp_takeSeq ha hpos (fun w => seqProbFrom a w xs)]
    calc ∑ w ∈ words Ω n, seqProbFrom a w xs * seqProb a w
        = ∑ w ∈ words Ω n, seqProb a (xs ++ w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← seqProb_perm hpos List.perm_append_comm, seqProb_append, mul_comm]
      _ = _ := sum_words_seqProb_append hpos _ n
  simp_rw [hint] at hlim
  rw [tendsto_nhds_unique hlim tendsto_const_nhds, seqProb, seqProbFrom_eq hpos]
  simp only [List.count_nil, add_zero, List.length_nil, Nat.cast_zero]
  rfl

end Finite

end SOA.Papers.Autodidactic
