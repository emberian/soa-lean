import SOA.Solomonoff.Randomness.Prediction

set_option autoImplicit false

/-!
# Does Solomonoff prediction give a definite anthropic answer in the limit?

An observer witnesses one existence-relevant event after another (the repeated incubator of
`SOA.Stream.Experiment`: a fair coin, one observer on heads, two on tails, the survivors see the
coin) and records the outcomes as a binary stream `z` (`true` is heads). SOA's prediction for
the next event is `M U (1 | z₁…zₙ)` for a universal monotone machine `U`. Finite-history
predictions depend on `U` without bound (`SOA.Solomonoff.LDependence`, switch machines). The
question is whether this dependence survives `n → ∞`: (a) convergence to a `U`-independent
limit, or (b) for every `v` in an interval some universal `U` converging to `v`.

## Answer

Neither (b) nor a `U`-dependent limit can occur, on *any* history; but the limit is not an
answer to the anthropic question either:

1. **Frequency forcing** (`Universal.tendsto_freq_of_tendsto_cond`). For every universal `U`,
   every infinite sequence `z` (computable or not, random or not) and every bit `b`: if
   `M U (b | z₁…zₙ)` converges, its limit is the limiting frequency of `b` in `z`, and that
   frequency exists. So limits never depend on `U` (`Universal.limit_unique`), and (b) is false
   for every history and every interval: a universal machine whose predictions converge along a
   stream with heads frequency `1/2` converges to `1/2`, never to anything in `[1/3, 1/2)`. The
   same holds for the Solomonoff-normalised predictions
   (`Universal.tendsto_freq_of_tendsto_normCondBit`).
2. **Convergence happens on the typical streams of every rational coin**
   (`Universal.ae_tendsto_cond_ratCoin`, Solomonoff's theorem in merging form). Under the coin
   `1/2` (the one-step law of the census rule `halfer`) the limit is `1/2`; under the coin `1/3`
   (the one-step law of `thirder`) it is `1/3`. The two coins concentrate on disjoint sets of
   streams, with heads frequency `1/2` and `1/3` (`ae_tendsto_freq_ratCoin`). So the limiting
   answer is definite and `U`-free, and it is *the frequency in the observer's own record*;
   `M U` does not decide between halfer and thirder, it reports back the record's frequency.
   Caveat on the anthropic reading: in the repeated incubator as modelled
   (`SOA.Stream.Experiment`), all lineages see the same coins, so every observer's actual record
   is a fair-coin stream and the limit along it is `1/2`. The address bridge yields the defective
   rule `leaky`; `thirder` is its normalisation (`Experiment.incubator_address_normalizedRule`;
   on each horizon `leaky = (3/4)ⁿ · thirder`, `Experiment.pathProb_leaky`), entered as a direct
   stream model. Sampling streams from the coin `1/3` therefore means weighting *possible
   histories* by their number of lineages, which is the thirder's (SIA) credence about which
   history is actual, not a process that produces records in the modelled world.
3. **What survives of `U`-dependence is non-convergence, and that is `U`-invariant too.**
   Whether the predictive distribution of `M U` stops leaking along `z` does not depend on `U`
   (`Universal.tendsto_leak_iff`, from `Universal.exists_mul_leak_le`). Hence the
   Hutter–Muchnik sequence of any one universal machine, which is Martin-Löf random, defeats
   *every* universal machine at once (`Universal.hmSeq_defeats_all`): along it no universal
   `V` has both one-bit predictions convergent (`Universal.not_tendsto_both_hmSeq`), and a
   prediction that converges converges to `1/2` while the other one diverges
   (`Universal.hmSeq_tendsto_cond`).

So the mixed picture is: no dependence on the machine in any limit; dependence on the sampling
measure, which the observer's own frequencies reveal; and exceptional random histories (the
Hutter–Muchnik sequences) along which no universal machine has both one-bit predictions
convergent. The set of histories along which the leak fails to vanish is the same for every
universal machine; that it is null under every computable sampling is Solomonoff's theorem and
is not restated here.

## Main definitions

* `ratCoin a b`: the rational coin `a / b` on binary words.
* `DominatesCoins ν`: some positive multiple of every rational coin lies below `ν`.
* `leak U x = 1 - M U (0 | x) - M U (1 | x)`.

## Main results

* `tendsto_freq_of_tendsto_cond`, `tendsto_freq_of_tendsto_normCondBit`: frequency forcing for
  any semimeasure that dominates the rational coins; `Universal.dominatesCoins` (via Levin's
  theorem, `lowerSemicomputable_ratCoin`) makes every `M U` one.
* `Universal.tendsto_freq_of_tendsto_cond`, `Universal.limit_unique`.
* `Universal.ae_tendsto_cond_ratCoin`: almost-sure convergence along coin streams;
  `ae_tendsto_freq_ratCoin`: with frequency forcing, the strong law for rational coins.
* `Universal.exists_mul_leak_le`, `Universal.tendsto_leak_iff`, `Universal.hmSeq_defeats_all`,
  `Universal.not_tendsto_both_hmSeq`, `Universal.hmSeq_tendsto_cond`.
* `tendsto_freq_half_of_le_two_pow`, `IsMLRandom.tendsto_freq`: sequences with
  `ν(z₁…zₙ) = O(2⁻ⁿ)`, in particular Martin-Löf random ones, have frequency `1/2`.

## Proof of frequency forcing

Let `pₖ = ν(b | z₁…zₖ) → v` and suppose the frequency of `b` is at least `v + δ` infinitely
often. Since `ν` is a semimeasure, `ν(z₁…zₙ) ≤ ∏ₖ qₖ` with `qₖ = pₖ` when `zₖ = b` and
`qₖ ≤ 1 - pₖ` otherwise (`log_le_sum_log_of_step`). Choose a rational coin `θ ∈ (v, v + δ)`
and a window `[w₀, w₁] ∋ v` containing all late `pₖ` (`exists_window`) such that the coin `θ`
beats every prediction in the window at frequency `θ`: `θ log(θ/w₁) + (1-θ) log((1-θ)/(1-w₀))
> 0` (for `v > 0` by continuity from the strict Gibbs inequality `binaryKL_pos`; for `v = 0`
directly). Since `ν ≥ C · coin θ`, at the times when the frequency exceeds `θ` the
log-likelihood of the coin exceeds that of `ν` by a linear amount, which contradicts the
constant bound (`eventually_lt_of_logBound`). The other side is the same argument for the bit
`!b` (`tendsto_freq`).

## Fidelity

* **The dichotomy** asks whether (i) there is an interval `I`, depending on the world model
  and not on `U`, such that for every universal `U`, `liminf/limsup p_U(m) ∈ I` almost
  surely; or (ii) for every `q` in the address–census hull `[1/3, 1/2]` there is a universal
  `U` with `p_U(m) → q` almost surely. Answer: (i) holds with the degenerate interval `{θ}` under each
  coin sampling `θ` (`Universal.ae_tendsto_cond_ratCoin`), so (ii) fails; frequency forcing
  sharpens this from "almost surely" to "on every history on which the predictions converge".
* **Scope.** The stream is the binary stream of witnessed outcomes, one symbol per event. A
  stream that interleaves other observations between the events is not treated: the coin
  comparison needs computable experts for the in-between symbols. Samplings are i.i.d. coins;
  for an arbitrary computable sampling measure the almost-sure statement is
  `Universal.ae_seqMeasure_mergesAlong` (the limit is the measure's own conditional).
* **Known versus new.** Almost-sure convergence is Solomonoff's theorem (here through
  Blackwell–Dubins merging, `SOA.Solomonoff.Merging`). That Martin-Löf random sequences obey
  the law of large numbers is classical. The domination `M ≥ 2^{-K(ξ)} ξ` of a computable coin
  mixture and its use for incomputable coins is Hutter (2007), §5 ("Universal is better than
  continuous M"); the argument used here is the individual-sequence form of that log-loss
  comparison. Frequency forcing as stated was not found in the literature searched (Hutter 2007,
  Hutter–Muchnik 2007, Lattimore–Hutter 2013, Leike–Hutter 2015, Sterkenburg's survey
  arXiv:2603.20274, web search). It is, however, a short consequence of known facts: domination
  of every rational coin gives `M` bounded log-loss regret against each of them on every
  individual sequence, and any predictor with sublinear regret against the constant experts
  whose forecasts converge must converge to the empirical frequency. The machine invariance of
  the leak and the exchange of quantifiers in Lattimore–Hutter's Theorem 3 (one random sequence
  for all universal machines) were also not found stated; both are short (Lattimore–Hutter's
  own proof already bounds the leak from below through the weight of one mixture component).
* `SOA.Solomonoff.Randomness.OnSequence` proves Lattimore–Hutter’s on-sequence Theorem 4
  (`Universal.exists_universal_isMLRandom_not_tendsto_cond`).
  Whether the *convergence* set of `M U`'s predictions (not just the set where the leak
  vanishes) is the same for all universal `U` is open here: `M V` is a convex combination of
  `M U` and a residual with weights bounded below, and the residual's predictions are not
  controlled.
* **Negative test.** `not_tendsto_freq_ratCoin_one_three`: the hypothesis `DominatesCoins`
  cannot be dropped; the single coin `1/3` predicts `1/3` forever along the all-heads stream.
  The two halves of item 3 also test each other: frequency forcing would contradict
  `Universal.hmSeq_defeats_all` if a universal machine could converge in both bits along the
  Hutter–Muchnik sequence.
* **Non-vacuity.** The examples at the end: a universal machine exists, its predictions
  converge almost surely under each rational coin (so the hypothesis of frequency forcing holds
  on a set of measure one), with limits `1/2` and `1/3` under the coins with the one-step laws
  of `halfer` and `thirder`.

## References

* M. Hutter, *On universal prediction and Bayesian confirmation*, arXiv:0709.1516 (2007),
  §5 (journal version: Theoretical Computer Science 384 (2007); the arXiv text was read).
* M. Hutter, A. Muchnik, *On semimeasures predicting Martin-Löf random sequences*, Theoretical
  Computer Science 382 (2007), 247–261, arXiv:0708.2319.
* T. Lattimore, M. Hutter, *On Martin-Löf convergence of Solomonoff's mixture*, TAMC 2013,
  LNCS 7876, 212–223 (Theorems 3 and 4).
* J. Leike, M. Hutter, *Bad universal priors and notions of optimality*, arXiv:1510.04931
  (2015; conference version COLT 2015). (For contrast: for AIXI no invariance theorem holds and a bad prior's bias
  persists forever; for passive prediction, frequency forcing shows the bias cannot persist in
  any limit.)
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

namespace SOA.Stream.Dichotomy

open SOA.Solomonoff

/-! ### Two inequalities about logarithms -/

/-- **Gibbs' inequality, strict, for two coins.** -/
theorem binaryKL_pos {θ v : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hne : θ ≠ v) :
    0 < θ * (log θ - log v) + (1 - θ) * (log (1 - θ) - log (1 - v)) := by
  have hθ1' : 0 < 1 - θ := by linarith
  have hv1' : 0 < 1 - v := by linarith
  have h1 : log (v / θ) < v / θ - 1 := log_lt_sub_one_of_pos (by positivity) (by
    intro h
    apply hne
    rw [div_eq_one_iff_eq hθ0.ne'] at h
    exact h.symm)
  have h2 : log ((1 - v) / (1 - θ)) ≤ (1 - v) / (1 - θ) - 1 :=
    log_le_sub_one_of_pos (div_pos hv1' hθ1')
  rw [log_div hv0.ne' hθ0.ne'] at h1
  rw [log_div hv1'.ne' hθ1'.ne'] at h2
  have k1 : θ * (v / θ - 1) = v - θ := by field_simp
  have k2 : (1 - θ) * ((1 - v) / (1 - θ) - 1) = θ - v := by field_simp; ring
  nlinarith [mul_lt_mul_of_pos_left h1 hθ0, mul_le_mul_of_nonneg_left h2 hθ1'.le]

/-! ### The counting core -/

/-- If, for every `n`, the log-likelihood of the first `n` bits under the coin `θ` is at most
`S n * a + (n - S n) * b + D`, where `S n` counts the ones, and the coin `θ` beats the pair
`(a, b)` at frequency `θ` (`κ > 0`), then eventually fewer than a fraction `θ` of the bits are
ones. -/
theorem eventually_lt_of_logBound {S : ℕ → ℕ} {θ a b D : ℝ}
    (hcoef : log (1 - θ) - b ≤ log θ - a)
    (hκ : 0 < θ * (log θ - a) + (1 - θ) * (log (1 - θ) - b))
    (hbound : ∀ n, (S n : ℝ) * log θ + ((n : ℝ) - S n) * log (1 - θ) ≤
      S n * a + ((n : ℝ) - S n) * b + D) :
    ∀ᶠ n in atTop, (S n : ℝ) < θ * n := by
  set κ := θ * (log θ - a) + (1 - θ) * (log (1 - θ) - b)
  have hev : ∀ᶠ n : ℕ in atTop, D < (n : ℝ) * κ :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hκ).eventually_gt_atTop D
  filter_upwards [hev] with n hn
  by_contra h
  push Not at h
  have h1 := hbound n
  have h2 := mul_le_mul_of_nonneg_right h (sub_nonneg.2 hcoef)
  nlinarith

/-! ### Products of predictions -/

theorem pos_of_step {m g : ℕ → ℝ} (hm : ∀ n, 0 < m n) (hstep : ∀ k, m (k + 1) ≤ m k * g k)
    (k : ℕ) : 0 < g k :=
  pos_of_mul_pos_right ((hm (k + 1)).trans_le (hstep k)) (hm k).le

/-- The log-likelihood of a history is at most the sum of the logarithms of the per-step
factors that bound it. -/
theorem log_le_sum_log_of_step {m g : ℕ → ℝ} (hm : ∀ n, 0 < m n) (hm0 : m 0 ≤ 1)
    (hstep : ∀ k, m (k + 1) ≤ m k * g k) (n : ℕ) :
    log (m n) ≤ ∑ k ∈ Finset.range n, log (g k) := by
  induction n with
  | zero => simpa using log_nonpos (hm 0).le hm0
  | succ n ih =>
    have hg := pos_of_step hm hstep n
    rw [Finset.sum_range_succ]
    calc log (m (n + 1)) ≤ log (m n * g n) := log_le_log (hm _) (hstep n)
      _ = log (m n) + log (g n) := log_mul (hm n).ne' hg.ne'
      _ ≤ _ := by linarith

theorem count_take_succ (z : Tape) (b : Bool) (n : ℕ) :
    (z.take (n + 1)).count b = (z.take n).count b + if z n = b then 1 else 0 := by
  rw [Tape.take_succ, List.count_append]
  by_cases h : z n = b <;> simp [h]

theorem count_add_count_not (z : Tape) (b : Bool) (n : ℕ) :
    (z.take n).count b + (z.take n).count (!b) = n := by
  have hl : (z.take n).length = n := by simp [Tape.take]
  cases b
  · rw [add_comm]; simp [hl]
  · simp [hl]

theorem count_not_eq (z : Tape) (b : Bool) (n : ℕ) :
    ((z.take n).count (!b) : ℝ) = n - (z.take n).count b := by
  have := count_add_count_not z b n
  rw [eq_sub_iff_add_eq, add_comm]
  exact_mod_cast this

theorem sum_range_ite_eq (z : Tape) (b : Bool) (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (if z k = b then x else y) =
      (z.take n).count b * x + (z.take n).count (!b) * y := by
  induction n with
  | zero => simp [Tape.take]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, count_take_succ, count_take_succ]
    cases hz : z n <;> cases b <;> simp <;> ring

/-- Below `θ`, a window around the limit `v` of the predictions in which the coin `θ` beats every
prediction of the window at frequency `θ`. -/
theorem exists_window {p : ℕ → ℝ} {v θ : ℝ} (hv0 : 0 ≤ v) (hvθ : v < θ) (hθ1 : θ < 1)
    (hp0 : ∀ k, 0 ≤ p k) (hp : Tendsto p atTop (𝓝 v)) :
    ∃ w₀ w₁ : ℝ, 0 < w₁ ∧ w₁ < θ ∧ w₀ < θ ∧ (∀ᶠ k in atTop, w₀ ≤ p k ∧ p k ≤ w₁) ∧
      0 < θ * (log θ - log w₁) + (1 - θ) * (log (1 - θ) - log (1 - w₀)) := by
  have hθ0 : 0 < θ := hv0.trans_lt hvθ
  have hθ1' : 0 < 1 - θ := by linarith
  rcases hv0.eq_or_lt with hv | hv
  · -- `v = 0`: no lower end is needed.
    subst hv
    set A : ℝ := 1 - (1 - θ) * log (1 - θ) / θ
    have hA : 1 ≤ A := by
      have : (1 - θ) * log (1 - θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθ1'.le (log_nonpos hθ1'.le (by linarith))
      have : (1 - θ) * log (1 - θ) / θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hθ0.le
      linarith
    refine ⟨0, θ * exp (-A), by positivity, ?_, hθ0, ?_, ?_⟩
    · calc θ * exp (-A) < θ * 1 :=
            mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by linarith)) hθ0
        _ = θ := mul_one θ
    · filter_upwards [hp.eventually (Iic_mem_nhds (show (0 : ℝ) < θ * exp (-A) by positivity))]
        with k hk
      exact ⟨hp0 k, hk⟩
    · rw [log_mul hθ0.ne' (exp_pos _).ne', log_exp, sub_zero, log_one, sub_zero]
      have : θ * (log θ - (log θ + -A)) + (1 - θ) * log (1 - θ) = θ := by
        simp only [A]
        field_simp
        ring
      rw [this]
      exact hθ0
  · -- `0 < v`: a symmetric window `[v - η, v + η]`.
    have hv1 : v < 1 := hvθ.trans hθ1
    set F : ℝ → ℝ := fun η =>
      θ * (log θ - log (v + η)) + (1 - θ) * (log (1 - θ) - log (1 - (v - η)))
    have hF0 : 0 < F 0 := by
      simp only [F, add_zero, sub_zero]
      exact binaryKL_pos hθ0 hθ1 hv hv1 hvθ.ne'
    have hcont : ContinuousAt F 0 := by
      simp only [F]
      have hne1 : v + (0 : ℝ) ≠ 0 := by rw [add_zero]; exact hv.ne'
      have hne2 : (1 : ℝ) - (v - 0) ≠ 0 := by
        rw [sub_zero]; exact (by linarith : (0 : ℝ) < 1 - v).ne'
      have h1 : ContinuousAt (fun η : ℝ => log (v + η)) 0 :=
        ContinuousAt.comp (f := fun η : ℝ => v + η) (Real.continuousAt_log hne1) (by fun_prop)
      have h2 : ContinuousAt (fun η : ℝ => log (1 - (v - η))) 0 :=
        ContinuousAt.comp (f := fun η : ℝ => 1 - (v - η)) (Real.continuousAt_log hne2)
          (by fun_prop)
      exact (continuousAt_const.mul (continuousAt_const.sub h1)).add
        (continuousAt_const.mul (continuousAt_const.sub h2))
    have hevF : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < F η :=
      nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hF0))
    have hevθ : ∀ᶠ η in 𝓝[>] (0 : ℝ), v + η < θ := by
      have : ∀ᶠ η in 𝓝 (0 : ℝ), v + η < θ := by
        filter_upwards [Iio_mem_nhds (show (0 : ℝ) < θ - v by linarith)] with η hη
        simp only [Set.mem_Iio] at hη
        linarith
      exact nhdsWithin_le_nhds this
    obtain ⟨η, ⟨hηF, hηθ⟩, hη0⟩ :=
      ((hevF.and hevθ).and self_mem_nhdsWithin).exists
    have hη0 : (0 : ℝ) < η := hη0
    refine ⟨v - η, v + η, by linarith, hηθ, by linarith, ?_, hηF⟩
    filter_upwards [hp.eventually (Icc_mem_nhds (show v - η < v by linarith)
      (show v < v + η by linarith))] with k hk
    exact hk

/-! ### Frequency forcing for an abstract predictor -/

section Abstract

variable {z : Tape} {b : Bool} {p m : ℕ → ℝ} {v : ℝ}

/-- One half of frequency forcing: if the predictions `p k` of the bit `b` tend to `v`, then
eventually the frequency of `b` is below `v + δ`. The hypotheses: `m n` is the probability of the
first `n` bits, it drops at each step at least by the predicted probability of the bit that
occurs (`hstep`), and it is at least a constant times the probability under every rational coin
(`hlow`). -/
theorem eventually_count_lt (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hp : Tendsto p atTop (𝓝 v)) (hm : ∀ n, 0 < m n) (hm0 : m 0 ≤ 1)
    (hstep : ∀ k, m (k + 1) ≤ m k * (if z k = b then p k else 1 - p k))
    (hlow : ∀ θ : ℚ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n,
      C * (θ : ℝ) ^ (z.take n).count b * (1 - (θ : ℝ)) ^ (z.take n).count (!b) ≤ m n)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ((z.take n).count b : ℝ) < (v + δ) * n := by
  have hv0 : 0 ≤ v := ge_of_tendsto' hp hp0
  have hcount : ∀ n, ((z.take n).count b : ℝ) ≤ n := fun n => by
    have := count_add_count_not z b n
    exact_mod_cast (Nat.le_add_right _ _).trans this.le
  by_cases hbig : 1 < v + δ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [hcount n]
  push Not at hbig
  obtain ⟨θ, hθv, hθδ⟩ := exists_rat_btwn (show v < v + δ by linarith)
  have hθ0 : (0 : ℝ) < θ := hv0.trans_lt hθv
  have hθ1 : (θ : ℝ) < 1 := hθδ.trans_le hbig
  obtain ⟨w₀, w₁, hw₁0, hw₁θ, hw₀θ, hev, hκ⟩ := exists_window hv0 hθv hθ1 hp0 hp
  obtain ⟨C, hC, hCle⟩ := hlow θ (by exact_mod_cast hθ0) (by exact_mod_cast hθ1)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  set g : ℕ → ℝ := fun k => if z k = b then p k else 1 - p k with hg_def
  set c : ℕ → ℝ := fun k => if z k = b then log w₁ else log (1 - w₀) with hc_def
  have hgpos : ∀ k, 0 < g k := pos_of_step hm hstep
  have hg1 : ∀ k, g k ≤ 1 := fun k => by
    simp only [hg_def]; split_ifs <;> linarith [hp0 k, hp1 k]
  have hgc : ∀ k, log (g k) ≤ c k + if k < K then |c k| else 0 := fun k => by
    split_ifs with hk
    · have := log_nonpos (hgpos k).le (hg1 k)
      linarith [neg_abs_le (c k)]
    · obtain ⟨hlo, hhi⟩ := hK k (not_lt.1 hk)
      have hpos := hgpos k
      simp only [hg_def, hc_def] at hpos ⊢
      split_ifs with hz
      · simp only [hz, ↓reduceIte] at hpos
        linarith [log_le_log hpos hhi]
      · simp only [hz, ↓reduceIte] at hpos
        linarith [log_le_log hpos (show 1 - p k ≤ 1 - w₀ by linarith)]
  have hE : ∀ n, ∑ k ∈ Finset.range n, (if k < K then |c k| else 0) ≤
      ∑ k ∈ Finset.range K, |c k| := fun n => by
    have hnn : ∀ k, 0 ≤ (if k < K then |c k| else 0) := fun k => by
      split_ifs <;> simp
    calc ∑ k ∈ Finset.range n, (if k < K then |c k| else 0)
        ≤ ∑ k ∈ Finset.range (K + n), (if k < K then |c k| else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun k _ _ => hnn k
      _ = ∑ k ∈ Finset.range K, |c k| := by
          rw [Finset.sum_range_add]
          have : ∑ x ∈ Finset.range n, (if K + x < K then |c (K + x)| else 0) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp
          rw [this, add_zero]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]
  set D : ℝ := ∑ k ∈ Finset.range K, |c k| - log C
  have hbound : ∀ n, ((z.take n).count b : ℝ) * log θ + ((n : ℝ) - (z.take n).count b) *
      log (1 - θ) ≤ (z.take n).count b * log w₁ + ((n : ℝ) - (z.take n).count b) *
      log (1 - w₀) + D := fun n => by
    have hlowlog : log C + (z.take n).count b * log θ + (z.take n).count (!b) * log (1 - θ) ≤
        log (m n) := by
      have h := log_le_log (by positivity) (hCle n)
      rwa [log_mul (by positivity) (by positivity), log_mul hC.ne' (by positivity),
        log_pow, log_pow] at h
    have hup := log_le_sum_log_of_step hm hm0 hstep n
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => hgc k
    rw [Finset.sum_add_distrib] at hsum
    have hc := sum_range_ite_eq z b (log w₁) (log (1 - w₀)) n
    rw [count_not_eq] at hlowlog hc
    have := hE n
    simp only [hc_def] at hsum
    linarith
  have hcoef : log (1 - θ) - log (1 - w₀) ≤ log θ - log w₁ := by
    have h1 : log (1 - θ) ≤ log (1 - w₀) := log_le_log (by linarith) (by linarith)
    have h2 : log w₁ ≤ log θ := log_le_log hw₁0 hw₁θ.le
    linarith
  filter_upwards [eventually_lt_of_logBound hcoef hκ hbound, eventually_gt_atTop 0]
    with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  nlinarith

/-- **Frequency forcing, abstract form.** If the predictions `p k` of the bit `b` converge to
`v`, under the hypotheses of `eventually_count_lt`, then the frequency of `b` converges to `v`. -/
theorem tendsto_freq (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hp : Tendsto p atTop (𝓝 v)) (hm : ∀ n, 0 < m n) (hm0 : m 0 ≤ 1)
    (hstep : ∀ k, m (k + 1) ≤ m k * (if z k = b then p k else 1 - p k))
    (hlow : ∀ θ : ℚ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n,
      C * (θ : ℝ) ^ (z.take n).count b * (1 - (θ : ℝ)) ^ (z.take n).count (!b) ≤ m n) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 v) := by
  -- the same statement for the other bit, with predictions `1 - p k`
  have hstep' : ∀ k, m (k + 1) ≤ m k * (if z k = !b then 1 - p k else 1 - (1 - p k)) :=
    fun k => by
      have := hstep k
      by_cases hz : z k = b
      · have : ¬ z k = !b := by rw [hz]; simp
        simp_all
      · have : z k = !b := by cases hzk : z k <;> cases b <;> simp_all
        simp_all
  have hlow' : ∀ θ : ℚ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n,
      C * (θ : ℝ) ^ (z.take n).count (!b) * (1 - (θ : ℝ)) ^ (z.take n).count (!!b) ≤ m n :=
    fun θ h0 h1 => by
      obtain ⟨C, hC, hle⟩ := hlow (1 - θ) (by linarith) (by linarith)
      refine ⟨C, hC, fun n => ?_⟩
      have := hle n
      push_cast at this
      rw [Bool.not_not, sub_sub_cancel] at *
      linarith [mul_comm ((θ : ℝ) ^ (z.take n).count (!b)) ((1 - (θ : ℝ)) ^ (z.take n).count b),
        this]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_count_lt hp0 hp1 hp hm hm0 hstep hlow (half_pos hε)
  have hdown := eventually_count_lt (z := z) (b := !b) (p := fun k => 1 - p k) (v := 1 - v)
    (fun k => by linarith [hp1 k]) (fun k => by linarith [hp0 k]) (tendsto_const_nhds.sub hp)
    hm hm0 hstep' hlow' (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hup.and hdown).and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast h3
  rw [count_not_eq] at h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
    nlinarith

end Abstract

/-! ### Rational coins are inside every universal semimeasure -/

/-- The rational coin `a / b` on words: a word with `i` ones and `j` zeros has probability
`aⁱ (b - a)ʲ / b^{i + j}`. -/
noncomputable def ratCoin (a b : ℕ) (x : List Bool) : ℝ≥0∞ :=
  ((a ^ x.count true * (b - a) ^ x.count false : ℕ) : ℝ≥0∞) / ((b ^ x.length : ℕ) : ℝ≥0∞)

theorem lowerSemicomputable_ratCoin (a b : ℕ) : LowerSemicomputable (ratCoin a b) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hct : ∀ c : Bool, Computable fun x : List Bool => x.count c := fun c =>
    (Computable.list_countP (f := fun x : List Bool => x) (p := fun _ y => y == c)
      Computable.id (Primrec.beq.to_comp.comp Computable.snd (Computable.const c)).to₂).of_eq
      fun x => rfl
  have hnum : Computable fun x : List Bool => a ^ x.count true * (b - a) ^ x.count false :=
    Primrec.nat_mul.to_comp.comp (hpow.to_comp.comp (Computable.const a) (hct true))
      (hpow.to_comp.comp (Computable.const (b - a)) (hct false))
  have hden : Computable fun x : List Bool => b ^ x.length :=
    hpow.to_comp.comp (Computable.const b) Computable.list_length
  refine ⟨fun x _ => (a ^ x.count true * (b - a) ^ x.count false, b ^ x.length),
    (hnum.pair hden).comp Computable.fst |>.to₂, fun _ => monotone_const, fun x => ?_⟩
  rw [iSup_const]
  rfl

theorem ratCoin_nil (a b : ℕ) : ratCoin a b [] = 1 := by
  simp [ratCoin]

theorem ratCoin_add {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (x : List Bool) :
    ratCoin a b (x ++ [false]) + ratCoin a b (x ++ [true]) = ratCoin a b x := by
  set N := a ^ x.count true * (b - a) ^ x.count false
  have hf : ratCoin a b (x ++ [false]) = ((N * (b - a) : ℕ) : ℝ≥0∞) / ((b ^ x.length * b : ℕ) : ℝ≥0∞) := by
    simp only [ratCoin, List.count_append, List.length_append, List.length_singleton, pow_succ, N]
    congr 2
    simp [pow_succ]; ring
  have ht : ratCoin a b (x ++ [true]) = ((N * a : ℕ) : ℝ≥0∞) / ((b ^ x.length * b : ℕ) : ℝ≥0∞) := by
    simp only [ratCoin, List.count_append, List.length_append, List.length_singleton, pow_succ, N]
    congr 2
    simp [pow_succ]; ring
  rw [hf, ht, ENNReal.div_add_div_same, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hab,
    show ((N * b : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) * b by push_cast; ring,
    show ((b ^ x.length * b : ℕ) : ℝ≥0∞) = ((b ^ x.length : ℕ) : ℝ≥0∞) * b by push_cast; ring,
    ENNReal.mul_div_mul_right _ _ (by simp; omega) (by simp)]
  rfl

theorem toReal_ratCoin {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (x : List Bool) :
    (ratCoin a b x).toReal = ((a : ℝ) / b) ^ x.count true * (1 - (a : ℝ) / b) ^ x.count false := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hl : x.length = x.count true + x.count false := (List.count_true_add_count_false x).symm
  rw [ratCoin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast [Nat.cast_sub hab]
  rw [hl, pow_add, div_pow, one_sub_div hb', div_pow]
  field_simp

theorem exists_nat_div_eq (θ : ℚ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ (θ : ℝ) = a / b := by
  have hn := Rat.num_pos.2 h0
  have heq : (θ : ℝ) = (θ.num.toNat : ℕ) / (θ.den : ℕ) := by
    rw [Rat.cast_def]
    congr 1
    have : ((θ.num.toNat : ℤ) : ℝ) = (θ.num : ℝ) := by
      rw [Int.toNat_of_nonneg hn.le]
    exact_mod_cast this.symm
  refine ⟨θ.num.toNat, θ.den, by omega, ?_, heq⟩
  have h1' : (θ : ℝ) < 1 := by exact_mod_cast h1
  rw [heq, div_lt_one (by exact_mod_cast θ.den_pos)] at h1'
  exact_mod_cast h1'

/-- **Every universal semimeasure dominates every rational coin.** -/
theorem _root_.SOA.Solomonoff.Universal.exists_coin_le_M {U : MonoMachine Bool} (hU : Universal U)
    (θ : ℚ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : List Bool,
      C * (θ : ℝ) ^ x.count true * (1 - (θ : ℝ)) ^ x.count false ≤ (M U x).toReal := by
  obtain ⟨a, b, ha, hab, hθ⟩ := exists_nat_div_eq θ h0 h1
  have hb : 0 < b := ha.trans hab
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq_of_tsum_le_of_ne_nil (lowerSemicomputable_ratCoin a b)
    (ratCoin_nil a b).le fun x => by
      rw [tsum_fintype, Fintype.sum_bool, add_comm, ratCoin_add hab.le hb]
  obtain ⟨C₀, hC₀, hdom⟩ := hU.dominates T
  set C₁ := min C₀ 1
  have hC₁ : C₁ ≠ 0 := by simp [C₁, hC₀]
  have hC₁top : C₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hle : ∀ x, C₁ * ratCoin a b x ≤ M U x := fun x => by
    rcases eq_or_ne x [] with rfl | hx
    · rw [ratCoin_nil a b, mul_one, M_nil]; exact min_le_right _ _
    · rw [← hT x hx]
      exact (by gcongr; exact min_le_left _ _ : C₁ * M T x ≤ C₀ * M T x).trans (hdom x)
  refine ⟨C₁.toReal, ENNReal.toReal_pos hC₁ hC₁top, fun x => ?_⟩
  have := ENNReal.toReal_mono (M_ne_top U x) (hle x)
  rw [ENNReal.toReal_mul, toReal_ratCoin hab.le hb, ← hθ] at this
  calc _ = C₁.toReal * ((θ : ℝ) ^ x.count true * (1 - (θ : ℝ)) ^ x.count false) := by ring
    _ ≤ _ := this

/-! ### Frequency forcing for semimeasures -/

section Semimeasure

variable {ν : List Bool → ℝ≥0∞}

/-- A semimeasure *dominates the rational coins* if for every rational `θ ∈ (0, 1)` some positive
multiple of the coin `θ` lies below it. Every universal `M U` does
(`Universal.exists_coin_le_M`), as does every Bayes mixture of coins whose prior charges every
rational. -/
def DominatesCoins (ν : List Bool → ℝ≥0∞) : Prop :=
  ∀ θ : ℚ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ x : List Bool,
    C * (θ : ℝ) ^ x.count true * (1 - (θ : ℝ)) ^ x.count false ≤ (ν x).toReal

theorem _root_.SOA.Solomonoff.Universal.dominatesCoins {U : MonoMachine Bool}
    (hU : Universal U) : DominatesCoins (M U) := hU.exists_coin_le_M

/-- The coin bounds along a sequence, for the bit `b`. -/
theorem DominatesCoins.take (hcoin : DominatesCoins ν) (z : Tape) (b : Bool) :
    ∀ θ : ℚ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ n,
      C * (θ : ℝ) ^ (z.take n).count b * (1 - (θ : ℝ)) ^ (z.take n).count (!b) ≤
        (ν (z.take n)).toReal := by
  intro θ h0 h1
  cases b
  · obtain ⟨C, hC, hle⟩ := hcoin (1 - θ) (by linarith) (by linarith)
    refine ⟨C, hC, fun n => ?_⟩
    have := hle (z.take n)
    push_cast at this
    rw [sub_sub_cancel] at this
    simp only [Bool.not_false]
    linarith [mul_comm ((θ : ℝ) ^ (z.take n).count false)
      ((1 - (θ : ℝ)) ^ (z.take n).count true)]
  · exact hcoin θ h0 h1 |>.imp fun C ⟨hC, hle⟩ => ⟨hC, fun n => by simpa using hle (z.take n)⟩

/-- **Frequency forcing.** Let `ν` be a semimeasure on binary words that dominates the rational
coins. Along *every* infinite sequence `z`, if the predicted probability `ν(b | z₁…zₙ)` of the bit
`b` converges, then the frequency of `b` among `z₁…zₙ` converges, to the same limit. -/
theorem tendsto_freq_of_tendsto_cond (hnil : ν [] ≤ 1)
    (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) (hcoin : DominatesCoins ν)
    (z : Tape) (b : Bool) {v : ℝ}
    (hv : Tendsto (fun n => (ν (z.take n ++ [b]) / ν (z.take n)).toReal) atTop (𝓝 v)) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 v) := by
  have hstepE : ∀ x c, ν (x ++ [c]) ≤ ν x := fun x c => by
    cases c
    · exact le_self_add.trans (hsemi x)
    · exact le_add_self.trans (hsemi x)
  have hle1 : ∀ x, ν x ≤ 1 := fun x => by
    induction x using List.reverseRecOn with
    | nil => exact hnil
    | append_singleton x c ih => exact (hstepE x c).trans ih
  have hfin : ∀ x, ν x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 x)
  -- the probability of every word is positive, from the fair coin
  obtain ⟨C, hC, hCle⟩ := hcoin (1 / 2) (by norm_num) (by norm_num)
  have hpos : ∀ x, 0 < (ν x).toReal := fun x =>
    lt_of_lt_of_le (by positivity) (hCle x)
  set m : ℕ → ℝ := fun n => (ν (z.take n)).toReal
  set p : ℕ → ℝ := fun n => (ν (z.take n ++ [b]) / ν (z.take n)).toReal
  have hp_eq : ∀ k, p k = (ν (z.take k ++ [b])).toReal / m k := fun k => ENNReal.toReal_div _ _
  have hp0 : ∀ k, 0 ≤ p k := fun k => ENNReal.toReal_nonneg
  have hp1 : ∀ k, p k ≤ 1 := fun k => by
    rw [hp_eq]
    exact div_le_one_of_le₀ (ENNReal.toReal_mono (hfin _) (hstepE _ _)) (hpos _).le
  have hlow := hcoin.take z b
  have hstep : ∀ k, m (k + 1) ≤ m k * (if z k = b then p k else 1 - p k) := fun k => by
    have hmk : m k ≠ 0 := (hpos _).ne'
    simp only [m, Tape.take_succ]
    split_ifs with hz
    · rw [hz, hp_eq, mul_div_cancel₀ _ hmk]
    · have hz' : z k = !b := by cases hzk : z k <;> cases b <;> simp_all
      have hsum : (ν (z.take k ++ [!b])).toReal + (ν (z.take k ++ [b])).toReal ≤ m k := by
        have h := hsemi (z.take k)
        rw [← ENNReal.toReal_add (hfin _) (hfin _)]
        refine ENNReal.toReal_mono (hfin _) ?_
        cases b
        · simpa [add_comm] using h
        · simpa using h
      rw [hz', mul_sub, mul_one, hp_eq, mul_div_cancel₀ _ hmk]
      linarith
  have hm0 : m 0 ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hle1 (z.take 0))
  exact tendsto_freq hp0 hp1 hv (fun n => hpos _) hm0 hstep hlow

/-- **Frequency forcing survives Solomonoff normalisation.** The same conclusion for the
normalised predictions `ν(x b) / (ν(x 0) + ν(x 1))` (`normCondBit`). -/
theorem tendsto_freq_of_tendsto_normCondBit (hnil : ν [] ≤ 1)
    (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) (hcoin : DominatesCoins ν)
    (z : Tape) (b : Bool) {v : ℝ}
    (hv : Tendsto (fun n => normCondBit (fun x => (ν x).toReal) (z.take n) b) atTop (𝓝 v)) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 v) := by
  have hstepE : ∀ x c, ν (x ++ [c]) ≤ ν x := fun x c => by
    cases c
    · exact le_self_add.trans (hsemi x)
    · exact le_add_self.trans (hsemi x)
  have hle1 : ∀ x, ν x ≤ 1 := fun x => by
    induction x using List.reverseRecOn with
    | nil => exact hnil
    | append_singleton x c ih => exact (hstepE x c).trans ih
  have hfin : ∀ x, ν x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 x)
  obtain ⟨C, hC, hCle⟩ := hcoin (1 / 2) (by norm_num) (by norm_num)
  have hpos : ∀ x, 0 < (ν x).toReal := fun x =>
    lt_of_lt_of_le (by positivity) (hCle x)
  set r : List Bool → ℝ := fun x => (ν x).toReal
  have hsumR : ∀ x, r (x ++ [false]) + r (x ++ [true]) ≤ r x := fun x => by
    simp only [r]
    rw [← ENNReal.toReal_add (hfin _) (hfin _)]
    exact ENNReal.toReal_mono (hfin _) (hsemi x)
  set m : ℕ → ℝ := fun n => r (z.take n)
  set p : ℕ → ℝ := fun n => normCondBit r (z.take n) b
  have hS : ∀ x, 0 < r (x ++ [false]) + r (x ++ [true]) := fun x => by
    have := hpos (x ++ [false]); have := hpos (x ++ [true]); simp only [r]; linarith
  have hp0 : ∀ k, 0 ≤ p k := fun k => div_nonneg (hpos _).le (hS _).le
  have hp1 : ∀ k, p k ≤ 1 := fun k => by
    simp only [p, normCondBit]
    rw [div_le_one (hS _)]
    cases b <;> linarith [hpos (z.take k ++ [false]), hpos (z.take k ++ [true])]
  have hstep : ∀ k, m (k + 1) ≤ m k * (if z k = b then p k else 1 - p k) := fun k => by
    set x := z.take k
    have hSx := hS x
    have hle : r (x ++ [false]) + r (x ++ [true]) ≤ m k := hsumR x
    simp only [m, Tape.take_succ, p, normCondBit]
    split_ifs with hz
    · rw [hz]
      calc r (x ++ [b]) = (r (x ++ [b]) / (r (x ++ [false]) + r (x ++ [true]))) *
            (r (x ++ [false]) + r (x ++ [true])) := by field_simp
        _ ≤ (r (x ++ [b]) / (r (x ++ [false]) + r (x ++ [true]))) * r x :=
            mul_le_mul_of_nonneg_left hle (div_nonneg (hpos _).le hSx.le)
        _ = _ := mul_comm _ _
    · have hz' : z k = !b := by cases hzk : z k <;> cases b <;> simp_all
      rw [hz']
      have h1 : 1 - r (x ++ [b]) / (r (x ++ [false]) + r (x ++ [true])) =
          r (x ++ [!b]) / (r (x ++ [false]) + r (x ++ [true])) := by
        rw [eq_div_iff hSx.ne', sub_mul, one_mul, div_mul_cancel₀ _ hSx.ne']
        cases b <;> simp
      rw [h1]
      calc r (x ++ [!b]) = (r (x ++ [!b]) / (r (x ++ [false]) + r (x ++ [true]))) *
            (r (x ++ [false]) + r (x ++ [true])) := by field_simp
        _ ≤ (r (x ++ [!b]) / (r (x ++ [false]) + r (x ++ [true]))) * r x :=
            mul_le_mul_of_nonneg_left hle (div_nonneg (hpos _).le hSx.le)
        _ = _ := mul_comm _ _
  have hm0 : m 0 ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hle1 (z.take 0))
  exact tendsto_freq hp0 hp1 hv (fun n => hpos _) hm0 hstep (hcoin.take z b)

end Semimeasure

/-! ### Frequency forcing for universal machines -/

section Universal

variable {U V : MonoMachine Bool}

/-- **Frequency forcing for Solomonoff prediction.** For every universal monotone machine `U`,
every infinite binary sequence `z` and every bit `b`: if the predictions `M U (b | z₁…zₙ)`
converge, their limit is the limiting frequency of `b` in `z` (which then exists). No randomness
or computability of `z` is assumed. -/
theorem _root_.SOA.Solomonoff.Universal.tendsto_freq_of_tendsto_cond (hU : Universal U)
    (z : Tape) (b : Bool) {v : ℝ}
    (hv : Tendsto (fun n => (Solomonoff.cond U (z.take n) [b]).toReal) atTop (𝓝 v)) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 v) :=
  SOA.Stream.Dichotomy.tendsto_freq_of_tendsto_cond (by simp) (M_append_false_add_true_le U)
    hU.dominatesCoins z b hv


/-- Frequency forcing for the normalised predictions of a universal machine. -/
theorem _root_.SOA.Solomonoff.Universal.tendsto_freq_of_tendsto_normCondBit (hU : Universal U)
    (z : Tape) (b : Bool) {v : ℝ}
    (hv : Tendsto (fun n => normCondBit (fun x => (M U x).toReal) (z.take n) b) atTop (𝓝 v)) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 v) :=
  SOA.Stream.Dichotomy.tendsto_freq_of_tendsto_normCondBit (by simp)
    (M_append_false_add_true_le U) hU.dominatesCoins z b hv

/-- **No machine dependence of limits.** If the predictions of two universal machines both
converge along the same sequence, they converge to the same value. -/
theorem _root_.SOA.Solomonoff.Universal.limit_unique (hU : Universal U) (hV : Universal V)
    (z : Tape) (b : Bool) {v w : ℝ}
    (hv : Tendsto (fun n => (Solomonoff.cond U (z.take n) [b]).toReal) atTop (𝓝 v))
    (hw : Tendsto (fun n => (Solomonoff.cond V (z.take n) [b]).toReal) atTop (𝓝 w)) : v = w :=
  tendsto_nhds_unique (hU.tendsto_freq_of_tendsto_cond z b hv)
    (hV.tendsto_freq_of_tendsto_cond z b hw)

theorem _root_.SOA.Solomonoff.Universal.toReal_M_pos (hU : Universal U) (x : List Bool) :
    0 < (M U x).toReal := by
  obtain ⟨C, hC, hle⟩ := hU.exists_coin_le_M (1 / 2) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by positivity) (hle x)

end Universal

/-! ### The leak is machine-invariant -/

section Leak

variable {U V : MonoMachine Bool}

/-- The predictive mass that `M U` loses after `x`: `1 - M U (0 | x) - M U (1 | x)`. -/
noncomputable def leak (U : MonoMachine Bool) (x : List Bool) : ℝ :=
  1 - (Solomonoff.cond U x [false]).toReal - (Solomonoff.cond U x [true]).toReal

theorem leak_eq (hU : Universal U) (x : List Bool) :
    leak U x = ((M U x).toReal - (M U (x ++ [false])).toReal - (M U (x ++ [true])).toReal) /
      (M U x).toReal := by
  have h := (hU.toReal_M_pos x).ne'
  rw [leak, Solomonoff.cond, Solomonoff.cond, ENNReal.toReal_div, ENNReal.toReal_div]
  field_simp

theorem toReal_M_add_le (U : MonoMachine Bool) (x : List Bool) :
    (M U (x ++ [false])).toReal + (M U (x ++ [true])).toReal ≤ (M U x).toReal := by
  rw [← ENNReal.toReal_add (M_ne_top U _) (M_ne_top U _)]
  exact ENNReal.toReal_mono (M_ne_top U _) (M_append_false_add_true_le U x)

theorem leak_nonneg (hU : Universal U) (x : List Bool) : 0 ≤ leak U x := by
  rw [leak_eq hU]
  exact div_nonneg (by linarith [toReal_M_add_le U x]) (hU.toReal_M_pos x).le

/-- **The leaks of two universal machines are comparable.** If `V` simulates `U` after `c` and
`U` simulates `V` after `c'`, then `2^{-|c|-|c'|} · leak U ≤ leak V` everywhere: `M V` is
`2^{-|c|} M U` plus a semimeasure, which can only add leak, and `M V ≤ 2^{|c'|} M U`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_mul_leak_le (hU : Universal U)
    (hV : Universal V) : ∃ κ : ℝ, 0 < κ ∧ ∀ x, κ * leak U x ≤ leak V x := by
  obtain ⟨c, hc⟩ := hV U
  obtain ⟨c', hc'⟩ := hU V
  set a : ℝ := 2⁻¹ ^ c.length
  set a' : ℝ := 2⁻¹ ^ c'.length
  refine ⟨a * a', by positivity, fun x => ?_⟩
  set R := residualAfter V c
  have hRfin : ∀ y, R y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (M_ne_top V y) ((hc.M_eq_add y).symm ▸ le_add_self)
  have hsplit : ∀ y, (M V y).toReal = a * (M U y).toReal + (R y).toReal := fun y => by
    rw [hc.M_eq_add y, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (M_ne_top U y)) (hRfin y),
      ENNReal.toReal_mul]
    simp [a]
  have hRsup : (R (x ++ [false])).toReal + (R (x ++ [true])).toReal ≤ (R x).toReal := by
    rw [← ENNReal.toReal_add (hRfin _) (hRfin _)]
    exact ENNReal.toReal_mono (hRfin _) (residualAfter_add_le V c x)
  have hdom : a' * (M V x).toReal ≤ (M U x).toReal := by
    have := ENNReal.toReal_mono (M_ne_top U x) (hc'.dominates x)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
  have hMU := hU.toReal_M_pos x
  have hMV := hV.toReal_M_pos x
  have hnumU : 0 ≤ (M U x).toReal - (M U (x ++ [false])).toReal - (M U (x ++ [true])).toReal := by
    linarith [toReal_M_add_le U x]
  rw [leak_eq hU, leak_eq hV, hsplit x, hsplit (x ++ [false]), hsplit (x ++ [true]),
    ← hsplit x]
  rw [mul_div_assoc', le_div_iff₀ hMV]
  have ha : 0 < a := by positivity
  have ha' : 0 < a' := by positivity
  set N := (M U x).toReal - (M U (x ++ [false])).toReal - (M U (x ++ [true])).toReal
  have hq : a' * (M V x).toReal / (M U x).toReal ≤ 1 := div_le_one_of_le₀ hdom hMU.le
  have hx := hsplit x
  calc a * a' * N / (M U x).toReal * (M V x).toReal
      = a * N * (a' * (M V x).toReal / (M U x).toReal) := by field_simp
    _ ≤ a * N * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ _ := by nlinarith

/-- **Whether the predictive distribution stops leaking along a sequence does not depend on the
universal machine.** -/
theorem _root_.SOA.Solomonoff.Universal.tendsto_leak_iff (hU : Universal U) (hV : Universal V)
    (z : Tape) :
    Tendsto (fun n => leak U (z.take n)) atTop (𝓝 0) ↔
      Tendsto (fun n => leak V (z.take n)) atTop (𝓝 0) := by
  have key : ∀ {U V : MonoMachine Bool}, Universal U → Universal V →
      Tendsto (fun n => leak V (z.take n)) atTop (𝓝 0) →
      Tendsto (fun n => leak U (z.take n)) atTop (𝓝 0) := by
    intro U V hU hV h
    obtain ⟨κ, hκ, hle⟩ := hU.exists_mul_leak_le hV
    refine squeeze_zero (fun n => leak_nonneg hU _) (fun n => ?_)
      (by simpa using h.div_const κ)
    rw [le_div_iff₀ hκ, mul_comm]
    exact hle _
  exact ⟨key hV hU, key hU hV⟩

/-- Along the Hutter–Muchnik sequence of `U` the predictive distribution of `U` keeps leaking at
least `2^{-k}` infinitely often. -/
theorem _root_.SOA.Solomonoff.Universal.not_tendsto_leak_hmSeq (hU : Universal U) :
    ¬ Tendsto (fun n => leak U ((hmSeq U).take n)) atTop (𝓝 0) := by
  intro h
  obtain ⟨k, hk⟩ := hU.frequently_cond_add_le
  have hpos : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  obtain ⟨n, hle, hlt⟩ := (hk.and_eventually (h.eventually (gt_mem_nhds hpos))).exists
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (Solomonoff.cond_le_one U ((hmSeq U).take n) [false])
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (Solomonoff.cond_le_one U ((hmSeq U).take n) [true])
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hf, ht⟩) (by simp), ENNReal.toReal_add hf ht,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h1
  simp only [leak] at hlt
  linarith

/-- **One random sequence defeats every universal machine.** The Hutter–Muchnik sequence of any
universal `U` is Martin-Löf random for the fair coin, and along it the predictive distribution of
*every* universal machine `V` fails to stop leaking. This is Lattimore–Hutter's Theorem 3 ("for
every universal mixture there is a random sequence..."), stated for the semimeasures `M V` of
universal monotone machines rather than for universal mixtures, with the quantifiers exchanged.
The first conjunct is `Universal.isMLRandom_hmSeq`. -/
theorem _root_.SOA.Solomonoff.Universal.hmSeq_defeats_all (hU : Universal U) :
    IsMLRandom tapeMeasure (hmSeq U) ∧ ∀ V : MonoMachine Bool, Universal V →
      ¬ Tendsto (fun n => leak V ((hmSeq U).take n)) atTop (𝓝 0) :=
  ⟨hU.isMLRandom_hmSeq, fun _ hV h => hU.not_tendsto_leak_hmSeq ((hU.tendsto_leak_iff hV _).2 h)⟩

/-- **Along the Hutter–Muchnik sequence no universal machine's predictions converge.** For every
universal `V`, the predictions `M V (0 | α₁…αₙ)` and `M V (1 | α₁…αₙ)` do not both converge:
if they did, by frequency forcing their limits would be the two limiting frequencies, which sum
to `1`, and the leak would tend to `0`. -/
theorem _root_.SOA.Solomonoff.Universal.not_tendsto_both_hmSeq (hU : Universal U)
    (hV : Universal V) {v w : ℝ}
    (hv : Tendsto (fun n => (Solomonoff.cond V ((hmSeq U).take n) [false]).toReal) atTop (𝓝 v))
    (hw : Tendsto (fun n => (Solomonoff.cond V ((hmSeq U).take n) [true]).toReal) atTop (𝓝 w)) : False := by
  have hf := hV.tendsto_freq_of_tendsto_cond (hmSeq U) false hv
  have ht := hV.tendsto_freq_of_tendsto_cond (hmSeq U) true hw
  have hsum : Tendsto (fun n => ((((hmSeq U).take n).count false : ℝ) / n +
      (((hmSeq U).take n).count true : ℝ) / n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have := count_add_count_not (hmSeq U) false n
    rw [← add_div, eq_div_iff hn', one_mul]
    exact_mod_cast this.symm
  have hvw : v + w = 1 := tendsto_nhds_unique (hf.add ht) hsum
  apply (hU.hmSeq_defeats_all).2 V hV
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hv |>.sub hw
  rw [sub_sub, hvw, sub_self] at this
  exact this

end Leak

/-! ### Sequences of fair-coin probability have frequency one half -/

section Balanced

variable {ν : List Bool → ℝ≥0∞}

theorem eventually_count_lt_of_le_two_pow (hcoin : DominatesCoins ν) {z : Tape} {K : ℝ}
    (hK : ∀ n, (ν (z.take n)).toReal ≤ K * 2⁻¹ ^ n) (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ((z.take n).count b : ℝ) < (2⁻¹ + δ) * n := by
  have hcount : ∀ n, ((z.take n).count b : ℝ) ≤ n := fun n => by
    have := count_add_count_not z b n
    exact_mod_cast (Nat.le_add_right _ _).trans this.le
  by_cases hbig : 1 < 2⁻¹ + δ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [hcount n]
  push Not at hbig
  obtain ⟨θ, hθv, hθδ⟩ := exists_rat_btwn (show (2⁻¹ : ℝ) < 2⁻¹ + δ by linarith)
  have hθ0 : (0 : ℝ) < θ := lt_trans (by norm_num) hθv
  have hθ1 : (θ : ℝ) < 1 := hθδ.trans_le hbig
  obtain ⟨C, hC, hCle⟩ := hcoin.take z b θ (by exact_mod_cast hθ0) (by exact_mod_cast hθ1)
  have hKpos : 0 < K := by
    have := (hCle 0).trans (hK 0)
    simp only [Tape.take, List.ofFn_zero, List.count_nil, pow_zero, mul_one] at this
    linarith
  have hbound : ∀ n, ((z.take n).count b : ℝ) * log θ + ((n : ℝ) - (z.take n).count b) *
      log (1 - θ) ≤ (z.take n).count b * (-log 2) + ((n : ℝ) - (z.take n).count b) *
      (-log 2) + (log K - log C) := fun n => by
    have h := log_le_log (by positivity) ((hCle n).trans (hK n))
    rw [log_mul (by positivity) (by positivity), log_mul hC.ne' (by positivity),
      log_pow, log_pow, log_mul hKpos.ne' (by positivity), log_pow, log_inv, count_not_eq] at h
    nlinarith
  have hcoef : log (1 - (θ : ℝ)) - -log 2 ≤ log θ - -log 2 := by
    have : log (1 - (θ : ℝ)) ≤ log θ := log_le_log (by linarith) (by linarith)
    linarith
  have hκ : 0 < (θ : ℝ) * (log θ - -log 2) + (1 - θ) * (log (1 - θ) - -log 2) := by
    have h := binaryKL_pos hθ0 hθ1 (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) hθv.ne'
    rw [log_inv, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, log_inv] at h
    exact h
  filter_upwards [eventually_lt_of_logBound hcoef hκ hbound, eventually_gt_atTop 0]
    with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  nlinarith

/-- **A sequence to which `ν` gives at most a constant times its fair-coin probability has
limiting frequency `1/2`.** -/
theorem tendsto_freq_half_of_le_two_pow (hcoin : DominatesCoins ν) {z : Tape} {K : ℝ}
    (hK : ∀ n, (ν (z.take n)).toReal ≤ K * 2⁻¹ ^ n) (b : Bool) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 2⁻¹) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((eventually_count_lt_of_le_two_pow hcoin hK b (half_pos hε)).and
      (eventually_count_lt_of_le_two_pow hcoin hK (!b) (half_pos hε))).and
      (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast h3
  rw [count_not_eq] at h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
    nlinarith

/-- **Martin-Löf random sequences obey the law of large numbers** (a classical fact), here as a
consequence of the Levin–Schnorr theorem and the coin bounds of a universal machine. -/
theorem _root_.SOA.Solomonoff.IsMLRandom.tendsto_freq {z : Tape}
    (hz : IsMLRandom tapeMeasure z) (b : Bool) :
    Tendsto (fun n => ((z.take n).count b : ℝ) / n) atTop (𝓝 2⁻¹) := by
  have hU := universalMachine_universal Bool
  obtain ⟨c, hc⟩ := (isMLRandom_iff_M hU).1 hz
  refine tendsto_freq_half_of_le_two_pow hU.dominatesCoins (K := 2 ^ c) (fun n => ?_) b
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (hc n)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using this

/-- **Along the Hutter–Muchnik sequence a converging prediction converges to `1/2`, and then the
prediction of the other bit diverges.** For universal `U` and `V`: if `M V (b | α₁…αₙ)`
converges, its limit is `1/2` and `M V (!b | α₁…αₙ)` has no limit. -/
theorem _root_.SOA.Solomonoff.Universal.hmSeq_tendsto_cond {U V : MonoMachine Bool}
    (hU : Universal U) (hV : Universal V) (b : Bool) {v : ℝ}
    (hv : Tendsto (fun n => (Solomonoff.cond V ((hmSeq U).take n) [b]).toReal) atTop (𝓝 v)) :
    v = 2⁻¹ ∧ ∀ w, ¬ Tendsto (fun n => (Solomonoff.cond V ((hmSeq U).take n) [!b]).toReal) atTop (𝓝 w) := by
  refine ⟨tendsto_nhds_unique (hV.tendsto_freq_of_tendsto_cond _ b hv)
    (hU.isMLRandom_hmSeq.tendsto_freq b), fun w hw => ?_⟩
  cases b
  · exact hU.not_tendsto_both_hmSeq hV hv hw
  · exact hU.not_tendsto_both_hmSeq hV hw hv

end Balanced

/-! ### Convergence along the streams of a coin -/

section Coins

variable {U : MonoMachine Bool}

theorem condWord_ratCoin_true {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : List Bool) :
    condWord (fun x => (ratCoin a b x).toReal) x [true] = (a : ℝ) / b := by
  have hb : 0 < b := ha.trans hab
  have hθ0 : (0 : ℝ) < a / b := by positivity
  have hθ1 : (0 : ℝ) < 1 - a / b := by
    rw [sub_pos, div_lt_one (by exact_mod_cast hb)]
    exact_mod_cast hab
  simp only [condWord, toReal_ratCoin hab.le hb]
  have e1 : (x ++ [true]).count true = x.count true + 1 := by simp
  have e2 : (x ++ [true]).count false = x.count false := by simp
  rw [e1, e2, pow_succ, div_eq_iff (by positivity)]
  ring

/-- **Along almost every stream of a rational coin, every universal machine predicts the coin.**
For the coin `θ = a / b` with `0 < a < b`, and every universal `U`, along almost every stream
of the coin `M U (1 | z₁…zₙ) → θ`. (Solomonoff's theorem in the merging form of
`Universal.ae_seqMeasure_mergesAlong`.) -/
theorem _root_.SOA.Solomonoff.Universal.ae_tendsto_cond_ratCoin (hU : Universal U) {a b : ℕ}
    (ha : 0 < a) (hab : a < b) :
    ∀ᵐ z ∂seqMeasure (ratCoin a b),
      Tendsto (fun n => (Solomonoff.cond U (z.take n) [true]).toReal) atTop (𝓝 ((a : ℝ) / b)) := by
  have hb : 0 < b := ha.trans hab
  have h := Universal.ae_seqMeasure_mergesAlong (lowerSemicomputable_ratCoin a b)
    (ratCoin_nil a b) (ratCoin_add hab.le hb) (isBitSemimeasure_M U) (fun _ => le_rfl) hU
  filter_upwards [h] with z hz
  have := (hz.1.tendsto_condWord_sub [true]).add_const ((a : ℝ) / b)
  simpa only [condWord_toReal_M, condWord_ratCoin_true ha hab, sub_add_cancel, zero_add]
    using this

/-- The strong law for a rational coin, recovered from Solomonoff's theorem and frequency
forcing: almost every stream of the coin `a / b` has heads frequency `a / b`. In particular the
coins `1/2` and `1/3` live on disjoint sets of streams. -/
theorem ae_tendsto_freq_ratCoin {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ z ∂seqMeasure (ratCoin a b),
      Tendsto (fun n : ℕ => ((z.take n).count true : ℝ) / n) atTop (𝓝 ((a : ℝ) / b)) := by
  have hU := universalMachine_universal Bool
  filter_upwards [hU.ae_tendsto_cond_ratCoin ha hab] with z hz
  exact hU.tendsto_freq_of_tendsto_cond z true hz

end Coins

/-! ### Examples: the incubator, and why the coin bounds are needed -/

section Examples

/-- The coins with the one-step laws of the incubator's two rules (`true` is heads): `1/2` for
the census rule `SOA.Stream.halfer` and `1/3` for the normalised address rule
`SOA.Stream.thirder` (a direct stream model; see the caveat in the module docstring). The
identification of these coins with the two kernels is by their one-step probabilities and is
not restated here. -/
example {U : MonoMachine Bool} (hU : Universal U) :
    (∀ᵐ z ∂seqMeasure (ratCoin 1 2),
      Tendsto (fun n => (Solomonoff.cond U (z.take n) [true]).toReal) atTop (𝓝 (1 / 2))) ∧
    (∀ᵐ z ∂seqMeasure (ratCoin 1 3),
      Tendsto (fun n => (Solomonoff.cond U (z.take n) [true]).toReal) atTop (𝓝 (1 / 3))) := by
  have h1 := hU.ae_tendsto_cond_ratCoin (a := 1) (b := 2) (by norm_num) (by norm_num)
  have h2 := hU.ae_tendsto_cond_ratCoin (a := 1) (b := 3) (by norm_num) (by norm_num)
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- **Negative test: the coin bounds cannot be dropped.** The single coin `1/3` is a measure
whose predictions converge (to `1/3`) along the all-heads sequence, whose frequency of heads is
`1`. It dominates only one coin. -/
theorem not_tendsto_freq_ratCoin_one_three :
    Tendsto (fun n => (ratCoin 1 3 (Tape.take (fun _ => true) n ++ [true]) /
        ratCoin 1 3 (Tape.take (fun _ => true) n)).toReal) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun n => ((Tape.take (fun _ => true) n).count true : ℝ) / n) atTop (𝓝 1) := by
  constructor
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [ENNReal.toReal_div]
    have := condWord_ratCoin_true (a := 1) (b := 3) (by norm_num) (by norm_num)
      (Tape.take (fun _ => true) n)
    rw [condWord] at this
    rw [this]
    norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (Tape.take (fun _ => true) n).count true = n := by
      simp [Tape.take]
    rw [this, div_self hn']

/-- **Non-vacuity**: a universal machine exists, and the hypothesis of frequency forcing (the
predictions converge) holds for it on a set of streams of measure one under each rational
coin. -/
example : ∃ U : MonoMachine Bool, Universal U ∧
    ∀ᵐ z ∂seqMeasure (ratCoin 1 3), ∃ v : ℝ,
      Tendsto (fun n => (Solomonoff.cond U (z.take n) [true]).toReal) atTop (𝓝 v) := by
  refine ⟨universalMachine Bool, universalMachine_universal Bool, ?_⟩
  filter_upwards [(universalMachine_universal Bool).ae_tendsto_cond_ratCoin (a := 1) (b := 3)
    (by norm_num) (by norm_num)] with z hz
  exact ⟨_, hz⟩

end Examples

end SOA.Stream.Dichotomy

#print axioms SOA.Stream.Dichotomy.tendsto_freq_of_tendsto_cond
#print axioms SOA.Stream.Dichotomy.tendsto_freq_of_tendsto_normCondBit
#print axioms SOA.Solomonoff.Universal.tendsto_freq_of_tendsto_cond
#print axioms SOA.Solomonoff.Universal.limit_unique
#print axioms SOA.Solomonoff.Universal.ae_tendsto_cond_ratCoin
#print axioms SOA.Solomonoff.Universal.exists_mul_leak_le
#print axioms SOA.Solomonoff.Universal.tendsto_leak_iff
#print axioms SOA.Solomonoff.Universal.hmSeq_defeats_all
#print axioms SOA.Solomonoff.Universal.not_tendsto_both_hmSeq
#print axioms SOA.Solomonoff.Universal.hmSeq_tendsto_cond
#print axioms SOA.Solomonoff.IsMLRandom.tendsto_freq
#print axioms SOA.Stream.Dichotomy.not_tendsto_freq_ratCoin_one_three
#print axioms SOA.Stream.Dichotomy.ae_tendsto_freq_ratCoin
