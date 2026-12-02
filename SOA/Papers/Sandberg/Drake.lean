import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

/-!
# Sandberg, Drexler and Ord, *Dissolving the Fermi paradox*: the probabilistic core

The paper's argument: the Drake equation gives an expected number `N` of civilisations in the
galaxy as a product of parameters. If the parameters are replaced by point estimates, the
probability of an empty galaxy is `exp (-N)` for one value of `N`, which is tiny whenever that
value is large. If instead the parameters carry their real uncertainty, `N` is a random variable
and the probability of an empty galaxy is the *average* of `exp (-N)`, which is large as soon as
`N` is small with appreciable probability, whatever its mean.

Here the uncertainty is a probability measure `π` on a parameter space `Θ` and `N : Θ → ℝ` is
the expected number of civilisations as a function of the parameters. Nothing is assumed about
the form of `N` (the Drake product) or of `π` except where stated.

## Main definitions

* `emptyProb π N = ∫ θ, exp (-N θ) ∂π`: the probability of an empty galaxy (the paper's footnote
  3, `∫ e^{-N} P(N) dN`).
* `bayes π ℓ s`: the posterior probability of the event `s` after an observation with
  likelihood `ℓ`.

## Main results

* `exp_neg_integral_le_emptyProb`: **the point-estimate value is a lower bound** (Jensen):
  `exp (-E N) ≤ emptyProb`.
* `exp_neg_mul_measureReal_le_emptyProb`, `emptyProb_le_measureReal_add`: for every `t ≥ 0`,
  `e^{-t} P(N ≤ t) ≤ emptyProb ≤ P(N ≤ t) + e^{-t}`. The first is the paper's mechanism ("it is
  not that unlikely to get a low product of these factors … after which a galaxy without ETI
  becomes quite likely"), the two together are its footnote 3 (`emptyProb ≈ Pr[N < 1]`).
* `exp_le_one_sub_div_pow`, `Real.one_sub_div_pow_le_exp_neg` (Mathlib): with `n` sites of
  probability `N / n` each, the probability that all fail lies between `exp (-N / (1 - N / n))`
  and `exp (-N)` (footnote 3, `(1 - N/N_MW)^{N_MW} ≈ e^{-N}`).
* `tendsto_measure_logScale`, `tendsto_emptyProb_logScale`: **log-broad uncertainty.** Let
  `N = exp (m + σ Z)` with `Z` of law `ρ` without an atom at `0` (`σ` is the log-uncertainty and
  `e^m` the median when `ρ` has median `0`). As `σ → ∞`, both `P(N ≤ x)` for every `x > 0` and
  `emptyProb` tend to `ρ (-∞, 0)`, whatever `m` is. For the log-normal distribution this is
  `1/2` (`tendsto_emptyProb_logNormal`).
* `tendsto_lintegral_logScale_top`: in the same limit the mean of `N` tends to `∞`, so the
  point-estimate value `exp (-E N)` tends to `0`.
* `measure_le_bayes_of_antitone`, `bayes_le_measure_of_monotone`: **updating on the Fermi
  observation.** A likelihood that is antitone in `N` raises `P(N ≤ x)` for every `x`; a
  monotone one lowers it.
* `bayes_fallible`: with a probability `p` of systematic failure of the observation, the
  posterior is `λ * prior + (1 - λ) * posterior` with `λ = p / (p + (1 - p) Z)`, where `Z` is
  the prior probability of the observation; `p ≤ λ ≤ p / Z` (`le_fallibleWeight`,
  `fallibleWeight_le_div`).

## Fidelity

* **Source claims.** §1.2: "the point estimate approach would produce a Fermi paradox … Monte
  Carlo simulation shows that this actually produces an empty galaxy 21.45 % of the time".
  Footnote 3: "The probability of an empty galaxy given `N` is `(1 − N/N_MW)^{N_MW} ≈ e^{−N}` …
  the difference between `∫ e^{−N} P(N) dN` and `Pr[N < 1]` is so small (1% in this case)".
  §3.2: "Even if all other parameters are set to the most optimistic point estimates … we still
  get 41 % credence that `N < 1`"; "shifting the median value … up by 10 orders of magnitude …
  the effect is minor, since the extremely broad left-hand tail extends far more than 10 orders
  of magnitude". §4: "Updating our credences based on the Fermi observation means lowering our
  credence in those parameter combinations that produce high likelihoods of abundant ETI".
  §4.1: "Given a probability `p_syst` of systematic failure, the update becomes
  `p_syst + (1 − p_syst) Pr[¬D|N]`. Thus the true posterior is just a linear interpolation
  between the prior and posterior one gets when ignoring systematic failure."
* **Proved.** The inequalities and limits above, for every prior. The limit theorems are an
  idealisation of the two remarks of §3.2, not the paper's model: as the log-uncertainty of a
  log-scale family tends to infinity, the probability of a value below `x` tends to `1/2` for
  every `x` and every median. In the paper the log-normal quantity is the abiogenesis rate
  (50 orders of magnitude), `f_l = 1 − e^{−λVt}` is capped at `1`, and `N` is monotone in the
  rate, so `tendsto_measure_logScale` applies to the rate; `tendsto_lintegral_logScale_top`
  (mean to infinity) is for an uncapped `N` and does not describe the paper's `N`. The paper's
  `41 %` and `32 %` are finite-`σ` values, not the limit.
* **Not proved.** None of the paper's numbers (`21.45 %`, `52 %`, `38 %`, Table 2): they are
  Monte Carlo results for particular priors. The Drake product and the particular
  log-uniform and log-normal factors of Table 1 are not modelled.
* **Source slip** (a misprint in the arXiv text; the paper's numbers follow the intended
  formula). §4.0.2 prints the spatial Poisson likelihood as
  `Pr[¬D|N, d] = 1 − e^{−4π(N/V)d³/3}`. That is the probability of a detection (the
  nearest-neighbour function of the caption of Figure 1): it is increasing in `N`, and by
  `bayes_le_measure_of_monotone` (`bayes_printedPoisson_le`) an update with it cannot raise
  `Pr[N < x]` for any `x`, while the paper's Table 2 reports a rise from `0.52` to `0.57`. The
  intended likelihood is `e^{−4π(N/V)d³/3}`, which raises it (`measure_le_bayes_poisson`).
* **Not a slip: the weight in §4.1.** The paper's sentence is correct as printed: the posterior
  with systematic failure is a convex combination of the prior and the posterior
  (`bayes_fallible`). The paper does not state the weight. It is `p / (p + (1 − p) Z)` on the
  prior, not `p`: at least `p` (`le_fallibleWeight`) and at most `p / Z`
  (`fallibleWeight_le_div`). For the paper's conclusion ("unless one assigns a very strong prior
  to `p_syst` being large, our qualitative conclusions still hold") this changes little: `Z`,
  the prior probability of no detection, is not small in the paper, since `Z ≥ Pr[A] · inf_A ℓ`
  for every event `A` and no detection is nearly certain on the `38 %` of the prior with
  `N < 10⁻¹⁰` (and Table 2's settlement row gives `Z ≤ 0.38 / 0.85`). So the weight is between
  `p` and about `2.6 p`. These numbers are the paper's Monte Carlo values and are not proved
  here.
* **Negative test.** `not_emptyProb_le_exp_neg_integral`: the Jensen inequality is strict and
  the point estimate can be wrong by any factor: for the two-point prior on `N ∈ {0, 2t}` the
  true probability is at least `1/2` and the point-estimate value is `e^{-t}`.
* **Non-vacuity.** `tendsto_emptyProb_logNormal` instantiates the limit theorems (the standard
  normal law has no atom and is symmetric).

## References

* A. Sandberg, E. Drexler, T. Ord, *Dissolving the Fermi paradox*, arXiv:1806.02404 (2018).
  Read: main text, §§1–6 (not the supplements).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace SOA.Fermi

/-! ### The probability of an empty galaxy -/

section Empty

variable {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) (N : Θ → ℝ)

/-- The probability of an empty galaxy when the expected number of civilisations `N` is
uncertain: the prior average of the Poisson probability `exp (-N)` of no civilisation. -/
noncomputable def emptyProb : ℝ := ∫ θ, Real.exp (-N θ) ∂π

variable {π N}

theorem integrable_exp_neg [IsFiniteMeasure π] (hN : Measurable N) (h0 : ∀ θ, 0 ≤ N θ) :
    Integrable (fun θ => Real.exp (-N θ)) π :=
  Integrable.of_bound (Real.measurable_exp.comp hN.neg).aestronglyMeasurable 1
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith [h0 θ]))

/-- **The point estimate is a lower bound** (Jensen's inequality). Replacing the uncertain `N` by
its mean underestimates the probability of an empty galaxy. -/
theorem exp_neg_integral_le_emptyProb [IsProbabilityMeasure π] (hN : Measurable N)
    (h0 : ∀ θ, 0 ≤ N θ) (hint : Integrable N π) :
    Real.exp (-∫ θ, N θ ∂π) ≤ emptyProb π N := by
  have := convexOn_exp.map_integral_le (μ := π) (f := fun θ => -N θ)
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hint.neg
    (integrable_exp_neg hN h0)
  rwa [integral_neg] at this

/-- **A low `N` with appreciable probability makes an empty galaxy likely.** -/
theorem exp_neg_mul_measureReal_le_emptyProb [IsFiniteMeasure π] (hN : Measurable N)
    (h0 : ∀ θ, 0 ≤ N θ) (t : ℝ) :
    Real.exp (-t) * π.real {θ | N θ ≤ t} ≤ emptyProb π N := by
  have hs : MeasurableSet {θ | N θ ≤ t} := hN measurableSet_Iic
  have e : ∫ θ, ({θ | N θ ≤ t}).indicator (fun _ => Real.exp (-t)) θ ∂π =
      Real.exp (-t) * π.real {θ | N θ ≤ t} := by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]
  rw [← e]
  refine integral_mono ((integrable_const _).indicator hs) (integrable_exp_neg hN h0) fun θ => ?_
  by_cases hθ : N θ ≤ t
  · rw [indicator_of_mem (show θ ∈ {θ | N θ ≤ t} from hθ)]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [indicator_of_notMem (show θ ∉ {θ | N θ ≤ t} from hθ)]
    exact (Real.exp_pos _).le

/-- The probability of an empty galaxy is at most `P(N ≤ t) + e^{-t}`. -/
theorem emptyProb_le_measureReal_add [IsProbabilityMeasure π] (hN : Measurable N)
    (h0 : ∀ θ, 0 ≤ N θ) (t : ℝ) :
    emptyProb π N ≤ π.real {θ | N θ ≤ t} + Real.exp (-t) := by
  have hs : MeasurableSet {θ | N θ ≤ t} := hN measurableSet_Iic
  have e : ∫ θ, (({θ | N θ ≤ t}).indicator (fun _ => (1 : ℝ)) θ + Real.exp (-t)) ∂π =
      π.real {θ | N θ ≤ t} + Real.exp (-t) := by
    rw [integral_add ((integrable_const _).indicator hs) (integrable_const _),
      integral_indicator_const _ hs, smul_eq_mul, mul_one, integral_const, probReal_univ,
      one_smul]
  rw [← e]
  refine integral_mono (integrable_exp_neg hN h0)
    (((integrable_const _).indicator hs).add (integrable_const _)) fun θ => ?_
  by_cases hθ : N θ ≤ t
  · simp only [indicator_of_mem (show θ ∈ {θ | N θ ≤ t} from hθ)]
    have : Real.exp (-N θ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [h0 θ])
    linarith [Real.exp_pos (-t)]
  · simp only [indicator_of_notMem (show θ ∉ {θ | N θ ≤ t} from hθ), zero_add]
    exact Real.exp_le_exp.2 (by linarith [not_le.1 hθ])

/-- With `n` sites of probability `t / n` each, the probability that all fail is at least
`exp (-t / (1 - t / n))`. Together with `Real.one_sub_div_pow_le_exp_neg` this is the paper's
`(1 − N/N_MW)^{N_MW} ≈ e^{−N}`. -/
theorem exp_le_one_sub_div_pow {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < n) :
    Real.exp (-t / (1 - t / n)) ≤ (1 - t / n) ^ n := by
  have hn : (0 : ℝ) < n := ht0.trans_lt ht
  have hx : 0 < 1 - t / n := by
    rw [sub_pos, div_lt_one hn]
    exact ht
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  rw [← Real.exp_log (pow_pos hx n), Real.log_pow, Real.exp_le_exp]
  have e : -t / (1 - t / n) = n * (1 - (1 - t / n)⁻¹) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hlog hn.le

end Empty

/-- **The point estimate can be wrong by any factor.** For every `t ≥ 0` there is a prior with
mean `E N = t`, so that the point-estimate probability of an empty galaxy is `e^{-t}`, under
which the probability of an empty galaxy is at least `1/2`: `N = 0` and `N = 2 t` with
probability `1/2` each. -/
theorem not_emptyProb_le_exp_neg_integral {t : ℝ} (ht : 0 ≤ t) :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π) (N : Bool → ℝ),
      (∀ b, 0 ≤ N b) ∧ ∫ θ, N θ ∂π = t ∧ 2⁻¹ ≤ emptyProb π N := by
  have hπ : ∀ f : Bool → ℝ, ∫ θ, f θ ∂((2⁻¹ : ℝ≥0) • Measure.dirac false +
      (2⁻¹ : ℝ≥0) • Measure.dirac true) = 2⁻¹ * f false + 2⁻¹ * f true := by
    intro f
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    simp [NNReal.smul_def]
  refine ⟨(2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true, ⟨?_⟩,
    fun b => bif b then 2 * t else 0, ?_, ?_, ?_⟩
  · simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ,
      mul_one]
    rw [ENNReal.coe_inv two_ne_zero]
    exact ENNReal.inv_two_add_inv_two
  · rintro (_ | _) <;> simp [ht]
  · rw [hπ]
    simp only [Bool.cond_false, Bool.cond_true]
    ring
  · rw [emptyProb, hπ]
    simp only [Bool.cond_false, Bool.cond_true, neg_zero, Real.exp_zero, mul_one]
    have := Real.exp_pos (-(2 * t))
    nlinarith

/-! ### Log-broad uncertainty -/

section LogScale

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

private theorem tendsto_mul_atBot {z : ℝ} (hz : z < 0) (m : ℝ) :
    Tendsto (fun σ : ℝ => m + σ * z) atTop atBot :=
  tendsto_atBot_add_const_left _ m (tendsto_id.atTop_mul_const_of_neg hz)

private theorem tendsto_mul_atTop {z : ℝ} (hz : 0 < z) (m : ℝ) :
    Tendsto (fun σ : ℝ => m + σ * z) atTop atTop :=
  tendsto_atTop_add_const_left _ m (tendsto_id.atTop_mul_const hz)

/-- **For log-broad uncertainty, `P(N ≤ x)` does not depend on `x` or on the median.** Let
`N = exp (m + σ Z)` with `Z` of law `ρ`, with no atom at `0`. As the log-uncertainty `σ` tends
to infinity, `P(N ≤ x)` tends to `ρ (-∞, 0)` for every `x > 0` and every `m`. -/
theorem tendsto_measure_logScale (h0 : ρ {0} = 0) (m : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun σ : ℝ => ρ {z | Real.exp (m + σ * z) ≤ x}) atTop (𝓝 (ρ (Iio 0))) := by
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop measurableSet_Iio
    (fun σ => (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul measurable_id)))
      measurableSet_Iic) ?_
  filter_upwards [compl_mem_ae_iff.2 h0] with z hz
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have := (Real.tendsto_exp_atBot.comp (tendsto_mul_atBot hneg m)).eventually_le_const hx
    filter_upwards [this] with σ hσ
    exact ⟨fun _ => hneg, fun _ => hσ⟩
  · exact absurd rfl hz
  · have := (Real.tendsto_exp_atTop.comp (tendsto_mul_atTop hpos m)).eventually_gt_atTop x
    filter_upwards [this] with σ hσ
    exact ⟨fun h => absurd h (not_le.2 hσ), fun h => absurd h (not_lt.2 hpos.le)⟩

/-- **For log-broad uncertainty the probability of an empty galaxy is `ρ (-∞, 0)`**, whatever
the median `e^m` of `N = exp (m + σ Z)` is. -/
theorem tendsto_emptyProb_logScale (h0 : ρ {0} = 0) (m : ℝ) :
    Tendsto (fun σ : ℝ => emptyProb ρ fun z => Real.exp (m + σ * z)) atTop
      (𝓝 (ρ.real (Iio 0))) := by
  have e : ρ.real (Iio 0) = ∫ z, (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z ∂ρ := by
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun σ => ?_) (Eventually.of_forall fun σ => ae_of_all _ fun z => ?_)
    (integrable_const _) ?_
  · exact (Real.measurable_exp.comp (Real.measurable_exp.comp
      (measurable_const.add (measurable_const.mul measurable_id))).neg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le)
  · filter_upwards [compl_mem_ae_iff.2 h0] with z hz
    rcases lt_trichotomy z 0 with hneg | rfl | hpos
    · rw [indicator_of_mem (show z ∈ Iio (0 : ℝ) from hneg)]
      have h1 : Tendsto (fun σ : ℝ => Real.exp (m + σ * z)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_mul_atBot hneg m)
      have h2 : Tendsto (fun σ : ℝ => Real.exp (-Real.exp (m + σ * z))) atTop
          (𝓝 (Real.exp (-0))) := (Real.continuous_exp.tendsto _).comp h1.neg
      simpa using h2
    · exact absurd rfl hz
    · rw [indicator_of_notMem (show z ∉ Iio (0 : ℝ) from not_lt.2 hpos.le)]
      have h1 := Real.tendsto_exp_atTop.comp (tendsto_mul_atTop hpos m)
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

omit [IsProbabilityMeasure ρ] in
/-- In the same limit the mean of `N` tends to infinity (when `ρ` charges the positive reals), so
the point-estimate probability `exp (-E N)` of an empty galaxy tends to `0`. -/
theorem tendsto_lintegral_logScale_top (hpos : ρ (Ioi 0) ≠ 0) (m : ℝ) :
    Tendsto (fun σ : ℝ => ∫⁻ z, ENNReal.ofReal (Real.exp (m + σ * z)) ∂ρ) atTop (𝓝 ⊤) := by
  -- some `δ > 0` has `ρ [δ, ∞) > 0`
  obtain ⟨δ, hδ, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ ρ (Ici δ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpos
    have : Ioi (0 : ℝ) = ⋃ n : ℕ, Ici (1 / ((n : ℝ) + 1)) := by
      ext z
      simp only [mem_Ioi, mem_iUnion, mem_Ici]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (by positivity) hn
    rw [this]
    exact measure_iUnion_null fun n => hcon _ (by positivity)
  have hlow : ∀ σ : ℝ, 0 ≤ σ → ENNReal.ofReal (Real.exp (m + σ * δ)) * ρ (Ici δ) ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp (m + σ * z)) ∂ρ := by
    intro σ hσ
    calc ENNReal.ofReal (Real.exp (m + σ * δ)) * ρ (Ici δ)
        = ∫⁻ _ in Ici δ, ENNReal.ofReal (Real.exp (m + σ * δ)) ∂ρ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in Ici δ, ENNReal.ofReal (Real.exp (m + σ * z)) ∂ρ :=
          setLIntegral_mono' measurableSet_Ici fun z hz => ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (by nlinarith [mem_Ici.1 hz]))
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (m + σ * z)) ∂ρ := setLIntegral_le_lintegral _ _
  have h1 : Tendsto (fun σ : ℝ => ENNReal.ofReal (Real.exp (m + σ * δ)) * ρ (Ici δ)) atTop
      (𝓝 ⊤) := by
    have h2 : Tendsto (fun σ : ℝ => ENNReal.ofReal (Real.exp (m + σ * δ))) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_mul_atTop hδ m))
    have := ENNReal.Tendsto.mul_const (b := ρ (Ici δ)) h2 (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hδρ] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    ((eventually_ge_atTop 0).mono hlow) (Eventually.of_forall fun _ => le_top)

/-- A probability measure on the line that is symmetric about `0` and has no atom there gives
the negative half-line probability `1/2`. -/
theorem measure_Iio_zero_of_symmetric (h0 : ρ {0} = 0) (hsymm : ρ.map (fun z => -z) = ρ) :
    ρ (Iio 0) = 2⁻¹ := by
  have h1 : ρ (Ioi 0) = ρ (Iio 0) := by
    conv_lhs => rw [← hsymm]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext z
    simp
  have h2 : ρ (Iio 0) + ρ (Ioi 0) = 1 := by
    have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      exact lt_asymm (mem_Iio.1 h1) (mem_Ioi.1 h2)
    rw [← measure_union hd measurableSet_Ioi, ← measure_univ (μ := ρ)]
    have : (Iio (0 : ℝ) ∪ Ioi 0) = {0}ᶜ := by
      ext z
      simp
    rw [this, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, tsub_zero]
  rw [h1, ← two_mul] at h2
  rw [ENNReal.eq_inv_of_mul_eq_one_left (a := ρ (Iio 0)) (b := 2) (by rwa [mul_comm])]

end LogScale

/-- **Log-normal uncertainty.** If `N` is log-normal with median `e^m` and log-standard
deviation `σ`, the probability of an empty galaxy tends to `1/2` as `σ → ∞`, for every `m`. -/
theorem tendsto_emptyProb_logNormal (m : ℝ) :
    Tendsto (fun σ : ℝ => emptyProb (ProbabilityTheory.gaussianReal 0 1)
      fun z => Real.exp (m + σ * z)) atTop (𝓝 2⁻¹) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have h0 : ProbabilityTheory.gaussianReal 0 1 {0} = 0 := measure_singleton 0
  have := tendsto_emptyProb_logScale (ProbabilityTheory.gaussianReal 0 1) h0 m
  rwa [Measure.real, measure_Iio_zero_of_symmetric _ h0
    (by simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this

/-! ### Updating on the Fermi observation -/

section Bayes

variable {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ)

/-- The posterior probability of the event `s` after an observation with likelihood `ℓ`
(the paper's `Pr[N | ¬D] = Pr[¬D | N] Pr[N] / Pr[¬D]`). -/
noncomputable def bayes (ℓ : Θ → ℝ≥0∞) (s : Set Θ) : ℝ≥0∞ :=
  (∫⁻ θ in s, ℓ θ ∂π) / ∫⁻ θ, ℓ θ ∂π

variable {π} [IsProbabilityMeasure π] {ℓ : Θ → ℝ≥0∞} {s : Set Θ}

/-- An observation raises the probability of every event on which its likelihood is at least as
large as off it. -/
theorem measure_le_bayes (hs : MeasurableSet s) (h : ∀ θ ∈ s, ∀ θ' ∉ s, ℓ θ' ≤ ℓ θ)
    (h0 : ∫⁻ θ, ℓ θ ∂π ≠ 0) (htop : ∫⁻ θ, ℓ θ ∂π ≠ ⊤) : π s ≤ bayes π ℓ s := by
  set c : ℝ≥0∞ := ⨅ θ ∈ s, ℓ θ with hc
  have hA : c * π s ≤ ∫⁻ θ in s, ℓ θ ∂π := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs fun θ hθ => iInf₂_le θ hθ
  have hB : ∫⁻ θ in sᶜ, ℓ θ ∂π ≤ c * π sᶜ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs.compl fun θ' hθ' => le_iInf₂ fun θ hθ => h θ hθ θ' hθ'
  rw [bayes, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop), ← lintegral_add_compl ℓ hs]
  calc π s * (∫⁻ θ in s, ℓ θ ∂π + ∫⁻ θ in sᶜ, ℓ θ ∂π)
      ≤ π s * (∫⁻ θ in s, ℓ θ ∂π + c * π sᶜ) := mul_le_mul_right (add_le_add_right hB _) _
    _ = π s * ∫⁻ θ in s, ℓ θ ∂π + c * π s * π sᶜ := by ring
    _ ≤ π s * ∫⁻ θ in s, ℓ θ ∂π + (∫⁻ θ in s, ℓ θ ∂π) * π sᶜ :=
        add_le_add_right (mul_le_mul_left hA _) _
    _ = (∫⁻ θ in s, ℓ θ ∂π) * (π s + π sᶜ) := by ring
    _ = ∫⁻ θ in s, ℓ θ ∂π := by rw [measure_add_measure_compl hs, measure_univ, mul_one]

/-- An observation lowers the probability of every event on which its likelihood is at most as
large as off it. -/
theorem bayes_le_measure (hs : MeasurableSet s) (h : ∀ θ ∈ s, ∀ θ' ∉ s, ℓ θ ≤ ℓ θ') :
    bayes π ℓ s ≤ π s := by
  set c : ℝ≥0∞ := ⨅ θ ∈ sᶜ, ℓ θ with hc
  have hA : ∫⁻ θ in s, ℓ θ ∂π ≤ c * π s := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs fun θ hθ => le_iInf₂ fun θ' hθ' => h θ hθ θ' hθ'
  have hB : c * π sᶜ ≤ ∫⁻ θ in sᶜ, ℓ θ ∂π := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs.compl fun θ hθ => iInf₂_le θ hθ
  rw [bayes]
  refine ENNReal.div_le_of_le_mul ?_
  conv_rhs => rw [← lintegral_add_compl ℓ hs]
  calc ∫⁻ θ in s, ℓ θ ∂π = (∫⁻ θ in s, ℓ θ ∂π) * (π s + π sᶜ) := by
        rw [measure_add_measure_compl hs, measure_univ, mul_one]
    _ = (∫⁻ θ in s, ℓ θ ∂π) * π s + (∫⁻ θ in s, ℓ θ ∂π) * π sᶜ := by ring
    _ ≤ (∫⁻ θ in s, ℓ θ ∂π) * π s + c * π s * π sᶜ :=
        add_le_add_right (mul_le_mul_left hA _) _
    _ = π s * (∫⁻ θ in s, ℓ θ ∂π + c * π sᶜ) := by ring
    _ ≤ π s * (∫⁻ θ in s, ℓ θ ∂π + ∫⁻ θ in sᶜ, ℓ θ ∂π) :=
        mul_le_mul_right (add_le_add_right hB _) _

variable {N : Θ → ℝ}

/-- **The Fermi observation raises `P(N ≤ x)`.** If the likelihood of the observation is an
antitone function of the expected number `N` of civilisations, the posterior probability of
`N ≤ x` is at least the prior probability, for every `x`. -/
theorem measure_le_bayes_of_antitone (hN : Measurable N) {L : ℝ → ℝ≥0∞} (hL : Antitone L) (x : ℝ)
    (h0 : ∫⁻ θ, L (N θ) ∂π ≠ 0) (htop : ∫⁻ θ, L (N θ) ∂π ≠ ⊤) :
    π {θ | N θ ≤ x} ≤ bayes π (fun θ => L (N θ)) {θ | N θ ≤ x} :=
  measure_le_bayes (hN measurableSet_Iic)
    (fun _ hθ _ hθ' => hL (le_trans hθ (not_le.1 hθ').le)) h0 htop

/-- If the likelihood is a monotone function of `N`, the observation lowers `P(N ≤ x)`. -/
theorem bayes_le_measure_of_monotone (hN : Measurable N) {L : ℝ → ℝ≥0∞} (hL : Monotone L)
    (x : ℝ) : bayes π (fun θ => L (N θ)) {θ | N θ ≤ x} ≤ π {θ | N θ ≤ x} :=
  bayes_le_measure (hN measurableSet_Iic) fun _ hθ _ hθ' => hL (le_trans hθ (not_le.1 hθ').le)

/-- The spatial Poisson update with the likelihood `e^{-a N}` of no civilisation within the
detection distance (`a = 4π d³ / (3 V)`) raises `P(N ≤ x)`. -/
theorem measure_le_bayes_poisson (hN : Measurable N) (hN0 : ∀ θ, 0 ≤ N θ) {a : ℝ} (ha : 0 ≤ a)
    (x : ℝ) (h0 : ∫⁻ θ, ENNReal.ofReal (Real.exp (-(a * N θ))) ∂π ≠ 0) :
    π {θ | N θ ≤ x} ≤
      bayes π (fun θ => ENNReal.ofReal (Real.exp (-(a * N θ)))) {θ | N θ ≤ x} := by
  refine measure_le_bayes_of_antitone (L := fun n => ENNReal.ofReal (Real.exp (-(a * n)))) hN
    (fun n n' hnn' => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) x h0 ?_
  · nlinarith
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ θ, ENNReal.ofReal (Real.exp (-(a * N θ))) ∂π ≤ ∫⁻ _, 1 ∂π :=
          lintegral_mono fun θ => ENNReal.ofReal_le_one.2
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha (hN0 θ))))
      _ = 1 := by rw [lintegral_one, measure_univ]

/-- **The likelihood printed in §4.0.2 would lower `P(N ≤ x)`.** The expression
`1 − e^{−a N}` is the probability of a detection; an update with it moves the distribution of
`N` upwards. -/
theorem bayes_printedPoisson_le (hN : Measurable N) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    bayes π (fun θ => ENNReal.ofReal (1 - Real.exp (-(a * N θ)))) {θ | N θ ≤ x} ≤
      π {θ | N θ ≤ x} := by
  refine bayes_le_measure_of_monotone (L := fun n => ENNReal.ofReal (1 - Real.exp (-(a * n)))) hN
    (fun n n' hnn' => ENNReal.ofReal_le_ofReal ?_) x
  have : Real.exp (-(a * n')) ≤ Real.exp (-(a * n)) := Real.exp_le_exp.2 (by nlinarith)
  linarith

/-- **Fallible observations.** If the observation fails systematically with probability `p`, so
that its likelihood is `p + (1 - p) ℓ`, the posterior is a convex combination of the prior and
of the posterior for `ℓ`, with weight `p / (p + (1 - p) Z)` on the prior, where `Z = ∫ ℓ dπ` is
the prior probability of the observation. -/
theorem bayes_fallible (hℓ : Measurable ℓ) (s : Set Θ) {p : ℝ≥0∞}
    (h0 : ∫⁻ θ, ℓ θ ∂π ≠ 0) (htop : ∫⁻ θ, ℓ θ ∂π ≠ ⊤) :
    bayes π (fun θ => p + (1 - p) * ℓ θ) s =
      p / (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π) * π s +
        (1 - p) * (∫⁻ θ, ℓ θ ∂π) / (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π) * bayes π ℓ s := by
  have e1 : ∫⁻ θ in s, (p + (1 - p) * ℓ θ) ∂π = p * π s + (1 - p) * ∫⁻ θ in s, ℓ θ ∂π := by
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hℓ]
  have e2 : ∫⁻ θ, (p + (1 - p) * ℓ θ) ∂π = p + (1 - p) * ∫⁻ θ, ℓ θ ∂π := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hℓ]
  rw [bayes, bayes, e1, e2]
  simp only [div_eq_mul_inv]
  calc (p * π s + (1 - p) * ∫⁻ θ in s, ℓ θ ∂π) * (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π)⁻¹
      = p * (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π)⁻¹ * π s +
          (1 - p) * (∫⁻ θ in s, ℓ θ ∂π) * (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π)⁻¹ * 1 := by ring
    _ = p * (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π)⁻¹ * π s +
          (1 - p) * (∫⁻ θ in s, ℓ θ ∂π) * (p + (1 - p) * ∫⁻ θ, ℓ θ ∂π)⁻¹ *
            ((∫⁻ θ, ℓ θ ∂π) * (∫⁻ θ, ℓ θ ∂π)⁻¹) := by rw [ENNReal.mul_inv_cancel h0 htop]
    _ = _ := by ring

omit [IsProbabilityMeasure π] in
/-- The weight of the prior in `bayes_fallible`, `p / (p + (1 - p) Z)` with `Z ≤ 1`, is at least
`p`. -/
theorem le_fallibleWeight {p Z : ℝ≥0∞} (hp : p ≤ 1) (hZ : Z ≤ 1) : p ≤ p / (p + (1 - p) * Z) := by
  have h1 : p + (1 - p) * Z ≤ 1 :=
    calc p + (1 - p) * Z ≤ p + (1 - p) * 1 := add_le_add_right (mul_le_mul_right hZ _) _
      _ = 1 := by rw [mul_one, add_tsub_cancel_of_le hp]
  calc p = p / 1 := (div_one p).symm
    _ ≤ p / (p + (1 - p) * Z) := ENNReal.div_le_div_left h1 _

omit [IsProbabilityMeasure π] in
/-- The weight of the prior in `bayes_fallible` is at most `p / Z`: it is of the order of `p`
unless the observation is unlikely a priori. -/
theorem fallibleWeight_le_div {p Z : ℝ≥0∞} (hp : p ≤ 1) (hZ : Z ≤ 1) :
    p / (p + (1 - p) * Z) ≤ p / Z := by
  refine ENNReal.div_le_div_left ?_ _
  calc Z = (p + (1 - p)) * Z := by rw [add_tsub_cancel_of_le hp, one_mul]
    _ = p * Z + (1 - p) * Z := add_mul _ _ _
    _ ≤ p + (1 - p) * Z := add_le_add_left ((mul_le_mul_right hZ _).trans (mul_one _).le) _

end Bayes

end SOA.Fermi
