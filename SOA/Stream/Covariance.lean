import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Monotone.Monovary
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Covariance: Cauchy–Schwarz, Chebyshev's association inequality, and strata of an event

General facts about `ProbabilityTheory.covariance` that Mathlib v4.36 does not have and that the
size-bias theory (`SOA.Stream.SizeBias`) and the sign rules (`SOA.Stream.Association`) need.

## Main results

* `covariance_eq_sub_of_integrable`: `cov[X, Y] = E[XY] - E[X] E[Y]` under integrability of `X`,
  `Y` and `X * Y` (Mathlib's `covariance_eq_sub` asks for `MemLp _ 2`, which rules out a bounded
  variable against a merely integrable one).
* `abs_covariance_le_sqrt_variance_mul`: **Cauchy–Schwarz**,
  `|cov[X, Y]| ≤ √Var[X] * √Var[Y]`.
* `covariance_nonneg_of_monovary`, `covariance_nonpos_of_antivary`: **Chebyshev's association
  inequality** (the one-variable Harris inequality): two functions that vary together have
  nonnegative covariance under every probability measure. This is the inequality cited as
  "Chebyschev's correlation inequality" by Arratia, Goldstein and Kochman (their (15)).
* `covariance_indicator_one_left`, `variance_indicator_one`, `covariance_indicator_eq_cond`:
  covariance with an event; `cov[1_s, Y] = p (1 - p) (E[Y | s] - E[Y | sᶜ])`.
* `unif`, `integral_unif`, `variance_unif`: the uniform law on a finite type, for instances.
* `covariance_eq_within_add_between`: the **law of total covariance for an event** `s` with
  `0 < p = μ s < 1`:
  `cov[X, Y] = p cov[X, Y | s] + (1 - p) cov[X, Y | sᶜ] + cov[X, 1_s] cov[Y, 1_s] / (p (1 - p))`.

## References

* R. Arratia, L. Goldstein, F. Kochman, *Size bias for one and all*, Probability Surveys 16
  (2019) 1–61, arXiv:1308.2729. Read: §§1–2 (the correlation inequality is used at (15)).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SOA.Stream

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {s : Set Ω}

/-! ### Covariance as `E[XY] - E[X] E[Y]` -/

/-- `cov[X, Y] = E[XY] - E[X] E[Y]` when `X`, `Y` and `X * Y` are integrable. -/
theorem covariance_eq_sub_of_integrable [IsProbabilityMeasure μ] (hX : Integrable X μ)
    (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    cov[X, Y; μ] = μ[fun ω => X ω * Y ω] - μ[X] * μ[Y] := by
  have h : ∀ ω, (X ω - μ[X]) * (Y ω - μ[Y]) =
      X ω * Y ω - μ[X] * Y ω - X ω * μ[Y] + μ[X] * μ[Y] := fun ω => by ring
  simp only [covariance, h]
  have i1 : Integrable (fun ω => μ[X] * Y ω) μ := hY.const_mul _
  have i2 : Integrable (fun ω => X ω * μ[Y]) μ := hX.mul_const _
  have i3 : Integrable (fun ω => X ω * Y ω - μ[X] * Y ω) μ := hXY.sub i1
  have i4 : Integrable (fun ω => X ω * Y ω - μ[X] * Y ω - X ω * μ[Y]) μ := i3.sub i2
  rw [integral_add i4 (integrable_const _), integral_sub i3 i2, integral_sub hXY i1,
    integral_const_mul, integral_mul_const, integral_const]
  simp

/-! ### Cauchy–Schwarz -/

/-- **Cauchy–Schwarz for covariance**: `cov[X, Y]² ≤ Var[X] * Var[Y]`. -/
theorem covariance_sq_le_variance_mul [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have key : ∀ t : ℝ, 0 ≤ Var[Y; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[X; μ] := by
    intro t
    have hZ : MemLp (X + t • Y) 2 μ := hX.add (hY.const_smul t)
    have h := variance_nonneg (X + t • Y) μ
    rw [← covariance_self hZ.aemeasurable, covariance_add_left hX (hY.const_smul t) hZ,
      covariance_add_right hX hX (hY.const_smul t),
      covariance_add_right (hY.const_smul t) hX (hY.const_smul t), covariance_smul_left,
      covariance_smul_right, covariance_smul_left, covariance_smul_right,
      covariance_self hX.aemeasurable, covariance_self hY.aemeasurable,
      covariance_comm Y X] at h
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

/-- **Cauchy–Schwarz for covariance**: `|cov[X, Y]| ≤ √Var[X] * √Var[Y]`. -/
theorem abs_covariance_le_sqrt_variance_mul [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : |cov[X, Y; μ]| ≤ √Var[X; μ] * √Var[Y; μ] := by
  rw [← Real.sqrt_mul (variance_nonneg X μ)]
  exact Real.abs_le_sqrt (covariance_sq_le_variance_mul hX hY)

/-! ### Chebyshev's association inequality -/

/-- **Chebyshev's association inequality.** If `X` and `Y` vary together (`Y ω < Y ω'` implies
`X ω ≤ X ω'`), their covariance is nonnegative, under every probability measure. -/
theorem covariance_nonneg_of_monovary [IsProbabilityMeasure μ] (h : Monovary X Y)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    0 ≤ cov[X, Y; μ] := by
  rw [covariance_eq_sub_of_integrable hX hY hXY]
  have hpt : ∀ z : Ω × Ω, 0 ≤ (X z.1 - X z.2) * (Y z.1 - Y z.2) := by
    intro z
    rcases lt_trichotomy (Y z.1) (Y z.2) with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h hlt)) (sub_nonpos.2 hlt.le)
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.2 (h hgt)) (sub_nonneg.2 hgt.le)
  have h1 : Integrable (fun z : Ω × Ω => X z.1 * Y z.1 * 1) (μ.prod μ) :=
    hXY.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun z : Ω × Ω => X z.1 * Y z.2) (μ.prod μ) := hX.mul_prod hY
  have h3 : Integrable (fun z : Ω × Ω => Y z.1 * X z.2) (μ.prod μ) := hY.mul_prod hX
  have h4 : Integrable (fun z : Ω × Ω => 1 * (X z.2 * Y z.2)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod hXY
  have hint : ∫ z, (X z.1 - X z.2) * (Y z.1 - Y z.2) ∂μ.prod μ =
      2 * (μ[fun ω => X ω * Y ω] - μ[X] * μ[Y]) := by
    have e : ∀ z : Ω × Ω, (X z.1 - X z.2) * (Y z.1 - Y z.2) =
        X z.1 * Y z.1 * 1 - X z.1 * Y z.2 - Y z.1 * X z.2 + 1 * (X z.2 * Y z.2) := fun z => by
      ring
    simp only [e]
    have h12 : Integrable (fun z : Ω × Ω => X z.1 * Y z.1 * 1 - X z.1 * Y z.2) (μ.prod μ) :=
      h1.sub h2
    have h123 : Integrable
        (fun z : Ω × Ω => X z.1 * Y z.1 * 1 - X z.1 * Y z.2 - Y z.1 * X z.2) (μ.prod μ) :=
      h12.sub h3
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_prod_mul (fun ω => X ω * Y ω) (fun _ => (1 : ℝ)), integral_prod_mul X Y,
      integral_prod_mul Y X, integral_prod_mul (fun _ => (1 : ℝ)) (fun ω => X ω * Y ω)]
    simp
    ring
  have := integral_nonneg (μ := μ.prod μ) hpt
  rw [hint] at this
  linarith

/-- If `X` and `Y` vary in opposite directions, their covariance is nonpositive. -/
theorem covariance_nonpos_of_antivary [IsProbabilityMeasure μ] (h : Antivary X Y)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    cov[X, Y; μ] ≤ 0 := by
  have h' : Monovary (-X) Y := fun i j hij => by simpa using h hij
  have := covariance_nonneg_of_monovary (μ := μ) h' hX.neg hY (by simpa using hXY.neg)
  rw [covariance_neg_left] at this
  linarith

/-! ### Covariance with an event -/

/-- `cov[1_s, Y] = E[Y; s] - P(s) E[Y]`. -/
theorem covariance_indicator_one_left [IsProbabilityMeasure μ] (hs : MeasurableSet s)
    (hY : Integrable Y μ) :
    cov[s.indicator 1, Y; μ] = ∫ ω in s, Y ω ∂μ - μ.real s * μ[Y] := by
  have e : (fun ω => s.indicator (1 : Ω → ℝ) ω * Y ω) = s.indicator Y := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  have hi : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  rw [covariance_eq_sub_of_integrable hi hY (by rw [e]; exact hY.indicator hs), e,
    integral_indicator hs, integral_indicator_one hs]

/-- The variance of an indicator is `p (1 - p)`. -/
theorem variance_indicator_one [IsProbabilityMeasure μ] (hs : MeasurableSet s) :
    Var[s.indicator 1; μ] = μ.real s * (1 - μ.real s) := by
  have hi : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  have h1 : ∫ ω in s, s.indicator (1 : Ω → ℝ) ω ∂μ = μ.real s := by
    rw [setIntegral_indicator hs, Set.inter_self]
    simp
  rw [← covariance_self hi.aemeasurable, covariance_indicator_one_left hs hi, h1,
    integral_indicator_one hs]
  ring

/-- The variance of an indicator is at most `1/4`. -/
theorem variance_indicator_one_le [IsProbabilityMeasure μ] (hs : MeasurableSet s) :
    Var[s.indicator 1; μ] ≤ 1 / 4 := by
  rw [variance_indicator_one hs]
  nlinarith [sq_nonneg (μ.real s - 1 / 2)]

theorem memLp_indicator_one [IsFiniteMeasure μ] (hs : MeasurableSet s) (p : ℝ≥0∞) :
    MemLp (s.indicator (1 : Ω → ℝ)) p μ :=
  (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet

/-- The integral under the conditional measure, as a set integral. -/
theorem integral_cond_eq (μ : Measure Ω) (s : Set Ω) (Y : Ω → ℝ) :
    ∫ ω, Y ω ∂μ[|s] = (μ.real s)⁻¹ * ∫ ω in s, Y ω ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem integrable_cond [IsFiniteMeasure μ] (hY : Integrable Y μ) (s : Set Ω) :
    Integrable Y μ[|s] := by
  by_cases h0 : μ s = 0
  · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 h0]
    simp
  · exact hY.integrableOn.smul_measure (ENNReal.inv_ne_top.2 h0)

/-- `P(s) * E[Y | s] = E[Y; s]`, also when `P(s) = 0`. -/
theorem real_mul_integral_cond [IsFiniteMeasure μ] (Y : Ω → ℝ) (s : Set Ω) :
    μ.real s * ∫ ω, Y ω ∂μ[|s] = ∫ ω in s, Y ω ∂μ := by
  rw [integral_cond_eq]
  by_cases h0 : μ.real s = 0
  · have hμ : μ s = 0 := (measureReal_eq_zero_iff).1 h0
    rw [h0, zero_mul, Measure.restrict_eq_zero.2 hμ, integral_zero_measure]
  · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- **Covariance with an event, as a difference of conditional means**:
`cov[1_s, Y] = p (1 - p) (E[Y | s] - E[Y | sᶜ])`. -/
theorem covariance_indicator_eq_cond [IsProbabilityMeasure μ] (hs : MeasurableSet s)
    (hY : Integrable Y μ) :
    cov[s.indicator 1, Y; μ] =
      μ.real s * μ.real sᶜ * (∫ ω, Y ω ∂μ[|s] - ∫ ω, Y ω ∂μ[|sᶜ]) := by
  rw [covariance_indicator_one_left hs hY, mul_sub]
  have h1 : μ.real s * μ.real sᶜ * ∫ ω, Y ω ∂μ[|s] = μ.real sᶜ * ∫ ω in s, Y ω ∂μ := by
    rw [mul_right_comm, real_mul_integral_cond, mul_comm]
  have h2 : μ.real s * μ.real sᶜ * ∫ ω, Y ω ∂μ[|sᶜ] = μ.real s * ∫ ω in sᶜ, Y ω ∂μ := by
    rw [mul_assoc, real_mul_integral_cond]
  rw [h1, h2, ← integral_add_compl hs hY, probReal_compl_eq_one_sub hs]
  ring

/-! ### The law of total covariance for an event -/

/-- **The law of total covariance for an event `s`** with `0 < P(s) < 1`: the covariance of `X`
and `Y` is the average of the covariances within the two strata, plus the term carried by the
event, `cov[X, 1_s] * cov[Y, 1_s] / Var[1_s]`. -/
theorem covariance_eq_within_add_between [IsProbabilityMeasure μ] (hs : MeasurableSet s)
    (h0 : μ.real s ≠ 0) (h1 : μ.real s ≠ 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    cov[X, Y; μ] =
      μ.real s * cov[X, Y; μ[|s]] + (1 - μ.real s) * cov[X, Y; μ[|sᶜ]] +
        cov[s.indicator 1, X; μ] * cov[s.indicator 1, Y; μ] / (μ.real s * (1 - μ.real s)) := by
  have hs0 : μ s ≠ 0 := fun h => h0 (by simp [Measure.real, h])
  have hc : μ.real sᶜ = 1 - μ.real s := probReal_compl_eq_one_sub hs
  have hc0 : μ sᶜ ≠ 0 := fun h => h1 (by
    have : μ.real sᶜ = 0 := by simp [Measure.real, h]
    linarith)
  have hq : (1 : ℝ) - μ.real s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have := cond_isProbabilityMeasure hs0
  have := cond_isProbabilityMeasure hc0
  rw [covariance_eq_sub_of_integrable hX hY hXY,
    covariance_eq_sub_of_integrable (integrable_cond hX s) (integrable_cond hY s)
      (integrable_cond hXY s),
    covariance_eq_sub_of_integrable (integrable_cond hX sᶜ) (integrable_cond hY sᶜ)
      (integrable_cond hXY sᶜ),
    covariance_indicator_one_left hs hX, covariance_indicator_one_left hs hY]
  simp only [integral_cond_eq, hc]
  rw [← integral_add_compl hs hX, ← integral_add_compl hs hY, ← integral_add_compl hs hXY]
  field_simp
  ring

/-! ### The uniform law on a finite type -/

section Uniform

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The uniform law on a finite type. -/
noncomputable def unif (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (unif α) :=
  ⟨by rw [unif, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)]⟩

omit [Nonempty α] in
theorem integral_unif (f : α → ℝ) : ∫ a, f a ∂unif α = (∑ a, f a) / Fintype.card α := by
  rw [unif, integral_smul_measure, integral_count]
  simp [div_eq_inv_mul]

/-- The variance under the uniform law, in elementary terms. -/
theorem variance_unif (f : α → ℝ) :
    Var[f; unif α] = (∑ a, f a ^ 2) / Fintype.card α - ((∑ a, f a) / Fintype.card α) ^ 2 := by
  rw [variance_eq_sub (MemLp.of_discrete), integral_unif, integral_unif]
  rfl

end Uniform

end SOA.Stream
