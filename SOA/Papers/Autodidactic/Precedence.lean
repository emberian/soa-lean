import Mathlib

/-!
# Smolin's Principle of Precedence as a reinforced urn: exchangeability and lock-in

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

* `seqProbFrom_eq`: the closed form of the probability of a continuation: a ratio of rising
  factorials `∏ₖ (a k + cₖ)^{(mₖ)} / (∑ a + |h|)^{(|xs|)}`.
* `seqProb_perm`: **exchangeability** — the law of the first `n` outcomes is invariant under
  permutations.
* `seqProb_append_singleton`, `sum_predictive`: it is a consistent family of probability laws.
* `litProb_cons`: **the literal rule locks in on its first outcome.** If the first outcome is
  drawn from `u` ("completely random") and every later outcome copies a uniformly chosen
  precedent, the run is constant with probability one: `P(x₁ … xₙ) = u x₁` if all `xᵢ = x₁`,
  and `0` otherwise.
* `exploreRule_eq_predictive`: with exploration `ξₙ = θ / (θ + n)`, base measure `u`, and the
  precedence function `f` of §4.5.2 specialised to §4.2's uniform copy rule, the exploration
  rule *is* the Pólya urn with pseudo-counts `θ u`; `exploreRule_zero_eq_predictive`: with
  `ξ = 0` it is the literal rule. (§4.5.2 itself is set in a growing spin system with a learned
  self-attention `f`; we transplant only its `ξ`-mixing to a fixed preparation context.)
* `exploreRule_not_exchangeable`: with a constant exploration rate `ξ ∈ (0, 1)` the process is
  not exchangeable, so the de Finetti/Pólya picture is special to the `θ / (θ + n)` schedule.

The almost-sure convergence of the frequencies to a random limit is in
`SOA.Papers.Autodidactic.PrecedenceLimit`.

## Fidelity

* **Source claims**: quoted above. The paper gives no formula; the urn is the direct reading of
  "pick out one of those randomly and copy its output", and the pseudo-counts encode the
  reservoir that the paper calls "that ensemble".
* **Verdict on "converges to time-independent probabilities"**: the probabilities do become
  time-independent, but *which* law is reached is itself random and fixed by the early history.
  In the literal reading (no reservoir) the limit is the point mass on the first, uniformly
  random, outcome (`litProb_cons`): every run is deterministic after one step. This is the case
  the paper's qualifier "if that ensemble is large enough" excludes, and Smolin 2012 §3 says so;
  it refutes the principle only as a rule for building up the first precedents. With a reservoir
  (real past precedents or pseudo-counts) the limit is a non-degenerate random law, concentrated
  near the reservoir frequency when the reservoir is large (`PrecedenceLimit`).
* **Negative test**: `exploreRule_not_exchangeable` refutes the nearby claim that every
  exploration schedule gives an exchangeable (de Finetti) process.
* **Non-vacuity**: the closed form and exchangeability need only `0 < ∑ a`, met by any reservoir; `litProb_cons` holds
  for every `u`.

## Bibliography

* S. Alexander, W. J. Cunningham, J. Lanier, L. Smolin, S. Stanojevic, M. W. Toomey,
  D. Wecker, *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §4.2, §4.5.2.
* L. Smolin, *Precedence and freedom in quantum physics*, arXiv:1205.3707 (2012), cited by the
  paper as [52]. Postulate 6: "The outcome of a measurement, M, on a system, S, is a randomly
  chosen member of M(E, S), the ensemble of outcomes of past instances of that measurement on
  identically prepared systems, in the case that the number of such precedents is large." §3
  states the lock-in of `litProb_cons` informally and proposes (after Müller) that a different
  rule, "the simplest rule, in the sense of algorithmic information theory", governs the early
  steps; neither paper specifies that rule.
* (Standard background, not re-read for this lane: the Blackwell–MacQueen urn, Ann. Statist. 1
  (1973).)
-/

open Finset

namespace SOA.Papers.Autodidactic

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
    rw [seqProbFrom, ih, predictive]
    have hden : 0 < ∑ j, a j + h.length := by positivity
    have hnum : ∀ k, rising (a k + h.count k) ((x :: xs).count k) =
        (if k = x then a x + h.count x else 1) *
          rising (a k + (h ++ [x]).count k) (xs.count k) := by
      intro k
      by_cases hk : k = x
      · subst hk
        simp only [List.count_cons_self, List.count_append, 
          rising_succ, ite_true, List.count_nil]
        push_cast; ring_nf
      · have hxk : (x == k) = false := by simpa using Ne.symm hk
        simp [List.count_append, hk, Ne.symm hk]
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

theorem seqProb_nonneg {a : Ω → ℝ} (ha : ∀ k, 0 ≤ a k) (xs : List Ω) : 0 ≤ seqProb a xs := by
  unfold seqProb
  generalize ([] : List Ω) = h
  induction xs generalizing h with
  | nil => simp [seqProbFrom]
  | cons x xs ih => exact mul_nonneg (predictive_nonneg ha h x) (ih _)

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

end SOA.Papers.Autodidactic
