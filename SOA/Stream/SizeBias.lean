import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import SOA.Stream.Covariance

set_option autoImplicit false

/-!
# Size-biased sampling

The **size-biased law** of a probability measure `μ` with respect to a nonnegative size
`n : Ω → ℝ≥0` gives every outcome a weight proportional to its size:
`sizeBiased μ n = (E[n])⁻¹ • μ.withDensity n` (Arratia–Goldstein–Kochman (9):
`E g(X*) = E(X g(X)) / E X`). It is the law of the outcome that a uniformly chosen *unit of
size* belongs to: the bus interval that covers a random time, the person at the end of a random
friendship tie, the world of a randomly addressed observer.

## Main results

* `integral_sizeBiased_sub_integral`: **the exact shift.** For every integrable `f`,
  `E_n[f] - E[f] = cov[f, n] / E[n]`; for an event, `sizeBiased_real_sub_real`:
  `P_n(s) - P(s) = cov[1_s, n] / E[n]`. Everything below that is not an algebraic property of
  the law is a consequence of this identity.
* `real_lt_sizeBiased_real_iff_cond`: for `0 < P(s) < 1`, `P(s) < P_n(s)` iff
  `E[n | sᶜ] < E[n | s]`.
* `abs_sizeBiased_real_sub_real_le`, `abs_sizeBiased_real_sub_real_le_half`: **the magnitude
  bound** (Cauchy–Schwarz): `|P_n(s) - P(s)| ≤ (√Var[n] / E[n]) * √(P(s) (1 - P(s)))`, at most
  half the coefficient of variation of the size.
* `integral_sizeBiased_self`, `integral_le_integral_sizeBiased_self`,
  `integral_sizeBiased_self_eq_iff`: **the inspection inequality**: the size-biased mean of the
  size is `E[n] + Var[n] / E[n]` (AGK (14) with `n = 1`), with equality iff `Var[n] = 0`.
* `integral_le_integral_sizeBiased_of_monovary`, `real_lt_le_sizeBiased_real_lt`: `X ≤_st X*`
  (AGK (15)).
* `sizeBiased_real_lt_real_of_bounds`: a size that is smaller everywhere on `s` than off it
  lowers the probability of `s`.
* `cond_sizeBiased`, `sizeBiased_indicator`, `sizeBiased_indicator_one`: conditioning commutes
  with size-biasing, and both are size-biasing by the truncated size; with `n = 1`, conditioning
  on an event *is* size-biasing by its indicator, so a selection effect is a size bias.
* `sizeBiased_smul`, `sizeBiased_const`, `sizeBiased_add`, `sizeBiased_mix`: the law does not see
  a constant factor of the size, and size-biasing by a sum is a mixture of the two size-biased
  laws with weights proportional to the mean sizes (AGK §2.2.6).
* Examples (inspection, friendship, Berkson), below.

The finite reweighting `tilt π g` of `SOA.Papers.Olum.Population` is this law on a finite
probability space (`Experiment.tilt_eq_sizeBiased` there).

## Fidelity

* **Source.** Arratia, Goldstein, Kochman (9): "`E g(X*) = E(X g(X)) / E X`"; (14):
  "`E(X*)ⁿ = E Xⁿ⁺¹ / E X`"; (15): "`P(X* > t) ≥ P(X > t)`". Here the size is a function `n` on
  an arbitrary probability space rather than the identity on `[0, ∞)`, so that one can ask
  about another variable (the event `s`); their `X*` is `(sizeBiased μ n).map n`.
* **Assumed.** `μ` is a probability measure, `n` is measurable with `0 < E[n] < ∞`. The bound
  needs `n ∈ L²`. Nothing else.
* **Negative tests.** `integral_sizeBiased_self_eq_iff`, `feld_mean_eq_iff`: the inspection
  inequality is an equality only for a constant size. `berkson_neg_iff`: no negative correlation
  when one event is null or the selection is almost sure.
* **Non-vacuity.** The examples instantiate the identity on finite timetables and graphs;
  `feld_star` (a star with three leaves: mean degree `3/2`, mean degree of a friend `2`).

## References

* S. L. Feld, *Why your friends have more friends than you do*, American Journal of Sociology
  96 (6) (1991) 1464–1477, doi:10.1086/229693. Full text obtained (JSTOR scan, OCR); the passages
  used are the abstract (p. 1464), pp. 1469–72 and notes 4–7.
* J. Berkson, *Limitations of the application of fourfold table analysis to hospital data*,
  Biometrics Bulletin 2 (1946) 47–53. Not obtained; the statement proved is the standard one
  for independent events and is self-contained.
* R. Arratia, L. Goldstein, F. Kochman, *Size bias for one and all*, Probability Surveys 16
  (2019) 1–61, arXiv:1308.2729. Read: §§1–2.
* R. Arratia, L. Goldstein, *Size bias, sampling, the waiting time paradox, and infinite
  divisibility: when is the increment independent?*, arXiv:1007.3910 (2010). Read: §§1–3.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SOA.Stream

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {n : Ω → ℝ≥0} {s e : Set Ω}
  {f : Ω → ℝ}

/-- The **size-biased law**: `μ` reweighted by the size `n` and normalised. -/
noncomputable def sizeBiased (μ : Measure Ω) (n : Ω → ℝ≥0) : Measure Ω :=
  (∫⁻ ω, n ω ∂μ)⁻¹ • μ.withDensity fun ω => (n ω : ℝ≥0∞)

theorem sizeBiased_apply (hs : MeasurableSet s) :
    sizeBiased μ n s = (∫⁻ ω, n ω ∂μ)⁻¹ * ∫⁻ ω in s, n ω ∂μ := by
  rw [sizeBiased, smul_apply, withDensity_apply _ hs, smul_eq_mul]

theorem isProbabilityMeasure_sizeBiased (h0 : ∫⁻ ω, n ω ∂μ ≠ 0) (htop : ∫⁻ ω, n ω ∂μ ≠ ⊤) :
    IsProbabilityMeasure (sizeBiased μ n) :=
  ⟨by rw [sizeBiased_apply MeasurableSet.univ, Measure.restrict_univ,
    ENNReal.inv_mul_cancel h0 htop]⟩

theorem sizeBiased_absolutelyContinuous (μ : Measure Ω) (n : Ω → ℝ≥0) : sizeBiased μ n ≪ μ :=
  (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)

/-! ### Algebra of the size -/

private theorem cancel_aux {c : ℝ≥0∞} (a b : ℝ≥0∞) (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    (c * a)⁻¹ * (c * b) = a⁻¹ * b := by
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_mul_mul_comm, ENNReal.inv_mul_cancel hc0 hc,
    one_mul]

/-- The size-biased law does not see a constant factor of the size. -/
theorem sizeBiased_smul (μ : Measure Ω) (n : Ω → ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) :
    sizeBiased μ (fun ω => c * n ω) = sizeBiased μ n := by
  ext t ht
  rw [sizeBiased_apply ht, sizeBiased_apply ht]
  simp only [ENNReal.coe_mul]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact cancel_aux _ _ (by simpa using hc) ENNReal.coe_ne_top

/-- **Size-biasing by a truncated size is conditioning first.** -/
theorem sizeBiased_indicator (he : MeasurableSet e) (h0 : μ e ≠ 0) (htop : μ e ≠ ⊤)
    (n : Ω → ℝ≥0) : sizeBiased μ (e.indicator n) = sizeBiased μ[|e] n := by
  ext t ht
  rw [sizeBiased_apply ht, sizeBiased_apply ht]
  simp only [ENNReal.coe_indicator]
  rw [lintegral_indicator he, setLIntegral_indicator he, ProbabilityTheory.cond,
    lintegral_smul_measure, Measure.restrict_smul, lintegral_smul_measure,
    Measure.restrict_restrict ht, Set.inter_comm t e]
  simp only [smul_eq_mul]
  exact (cancel_aux _ _ (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 h0)).symm

/-- **Conditioning a size-biased law is size-biasing by the truncated size.** -/
theorem cond_sizeBiased_eq_indicator (he : MeasurableSet e) (h0 : ∫⁻ ω, n ω ∂μ ≠ 0)
    (htop : ∫⁻ ω, n ω ∂μ ≠ ⊤) : (sizeBiased μ n)[|e] = sizeBiased μ (e.indicator n) := by
  ext t ht
  rw [cond_apply he, sizeBiased_apply he, sizeBiased_apply (he.inter ht), sizeBiased_apply ht]
  simp only [ENNReal.coe_indicator]
  rw [lintegral_indicator he, setLIntegral_indicator he]
  exact cancel_aux _ _ (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 h0)

/-- **Conditioning commutes with size-biasing**: the posterior of the size-biased law is the
size-biased law of the posterior. -/
theorem cond_sizeBiased (he : MeasurableSet e) (h0 : ∫⁻ ω, n ω ∂μ ≠ 0)
    (htop : ∫⁻ ω, n ω ∂μ ≠ ⊤) (he0 : μ e ≠ 0) (hetop : μ e ≠ ⊤) :
    (sizeBiased μ n)[|e] = sizeBiased μ[|e] n := by
  rw [cond_sizeBiased_eq_indicator he h0 htop, sizeBiased_indicator he he0 hetop]

/-- **A selection effect is a size bias**: conditioning on an event is size-biasing by its
indicator. -/
theorem sizeBiased_indicator_one (he : MeasurableSet e) (h0 : μ e ≠ 0) (htop : μ e ≠ ⊤) :
    sizeBiased μ (e.indicator 1) = μ[|e] := by
  rw [sizeBiased_indicator he h0 htop]
  have := cond_isProbabilityMeasure_of_finite h0 htop
  simp [sizeBiased]

/-- **Size-biasing by a sum is a mixture** of the two size-biased laws, with weights
proportional to the mean sizes. -/
theorem sizeBiased_add {n₀ n₁ : Ω → ℝ≥0} (hn₀ : Measurable n₀) (h₀ : ∫⁻ ω, n₀ ω ∂μ ≠ 0)
    (h₀' : ∫⁻ ω, n₀ ω ∂μ ≠ ⊤) (h₁ : ∫⁻ ω, n₁ ω ∂μ ≠ 0) (h₁' : ∫⁻ ω, n₁ ω ∂μ ≠ ⊤) :
    sizeBiased μ (fun ω => n₀ ω + n₁ ω) =
      ((∫⁻ ω, n₀ ω ∂μ) / (∫⁻ ω, n₀ ω ∂μ + ∫⁻ ω, n₁ ω ∂μ)) • sizeBiased μ n₀ +
        ((∫⁻ ω, n₁ ω ∂μ) / (∫⁻ ω, n₀ ω ∂μ + ∫⁻ ω, n₁ ω ∂μ)) • sizeBiased μ n₁ := by
  have hm : Measurable fun ω => (n₀ ω : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hn₀
  ext t ht
  rw [add_apply, smul_apply, smul_apply, sizeBiased_apply ht,
    sizeBiased_apply ht, sizeBiased_apply ht]
  simp only [ENNReal.coe_add, smul_eq_mul]
  rw [lintegral_add_left hm, lintegral_add_left hm, mul_add]
  congr 1
  · rw [ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc _ _ (∫⁻ ω in t, (n₀ ω : ℝ≥0∞) ∂μ),
      ENNReal.mul_inv_cancel h₀ h₀', one_mul]
  · rw [ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc _ _ (∫⁻ ω in t, (n₁ ω : ℝ≥0∞) ∂μ),
      ENNReal.mul_inv_cancel h₁ h₁', one_mul]

/-- **Size-biasing by a weighted sum is a mixture**: with weights `a₀`, `a₁` on the two sizes,
the mixing weights are proportional to `aᵢ E[nᵢ]`. -/
theorem sizeBiased_mix {n₀ n₁ : Ω → ℝ≥0} {a₀ a₁ : ℝ≥0} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (hn₀ : Measurable n₀) (h₀ : ∫⁻ ω, n₀ ω ∂μ ≠ 0) (h₀' : ∫⁻ ω, n₀ ω ∂μ ≠ ⊤)
    (h₁ : ∫⁻ ω, n₁ ω ∂μ ≠ 0) (h₁' : ∫⁻ ω, n₁ ω ∂μ ≠ ⊤) :
    sizeBiased μ (fun ω => a₀ * n₀ ω + a₁ * n₁ ω) =
      ((a₀ * ∫⁻ ω, n₀ ω ∂μ) / (a₀ * ∫⁻ ω, n₀ ω ∂μ + a₁ * ∫⁻ ω, n₁ ω ∂μ)) • sizeBiased μ n₀ +
        ((a₁ * ∫⁻ ω, n₁ ω ∂μ) / (a₀ * ∫⁻ ω, n₀ ω ∂μ + a₁ * ∫⁻ ω, n₁ ω ∂μ)) •
          sizeBiased μ n₁ := by
  have e₀ : ∫⁻ ω, ((a₀ * n₀ ω : ℝ≥0) : ℝ≥0∞) ∂μ = a₀ * ∫⁻ ω, n₀ ω ∂μ := by
    simp only [ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have e₁ : ∫⁻ ω, ((a₁ * n₁ ω : ℝ≥0) : ℝ≥0∞) ∂μ = a₁ * ∫⁻ ω, n₁ ω ∂μ := by
    simp only [ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have c₀ : (a₀ : ℝ≥0∞) ≠ 0 := by simpa using ha₀
  have c₁ : (a₁ : ℝ≥0∞) ≠ 0 := by simpa using ha₁
  have h := sizeBiased_add (μ := μ) (n₀ := fun ω => a₀ * n₀ ω) (n₁ := fun ω => a₁ * n₁ ω)
    (hn₀.const_mul a₀) (by rw [e₀]; exact mul_ne_zero c₀ h₀)
    (by rw [e₀]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h₀')
    (by rw [e₁]; exact mul_ne_zero c₁ h₁)
    (by rw [e₁]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h₁')
  rw [e₀, e₁, sizeBiased_smul μ n₀ ha₀, sizeBiased_smul μ n₁ ha₁] at h
  exact h

/-- Size-biasing by a constant does nothing. -/
theorem sizeBiased_const [IsProbabilityMeasure μ] {k : ℝ≥0} (hk : k ≠ 0) :
    sizeBiased μ (fun _ => k) = μ := by
  rw [sizeBiased, withDensity_const, lintegral_const, measure_univ, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using hk) ENNReal.coe_ne_top, one_smul]

/-! ### Integrals under the size-biased law -/

section Real

variable (hn : Measurable n) (hni : Integrable (fun ω => (n ω : ℝ)) μ)
  (hpos : 0 < ∫ ω, (n ω : ℝ) ∂μ)

include hni in
theorem lintegral_size_eq : ∫⁻ ω, n ω ∂μ = ENNReal.ofReal (∫ ω, (n ω : ℝ) ∂μ) :=
  lintegral_coe_eq_integral n hni

include hni hpos in
theorem lintegral_size_ne_zero : ∫⁻ ω, n ω ∂μ ≠ 0 := by
  rw [lintegral_size_eq hni]
  simpa using hpos

include hni in
theorem lintegral_size_ne_top : ∫⁻ ω, n ω ∂μ ≠ ⊤ := by
  rw [lintegral_size_eq hni]
  exact ENNReal.ofReal_ne_top

include hni hpos in
theorem isProbabilityMeasure_sizeBiased' : IsProbabilityMeasure (sizeBiased μ n) :=
  isProbabilityMeasure_sizeBiased (lintegral_size_ne_zero hni hpos) (lintegral_size_ne_top hni)

include hn hni hpos in
/-- `E_n[f] = E[n f] / E[n]` (Arratia–Goldstein–Kochman (9)). -/
theorem integral_sizeBiased (f : Ω → ℝ) :
    ∫ ω, f ω ∂sizeBiased μ n = (∫ ω, (n ω : ℝ) ∂μ)⁻¹ * ∫ ω, n ω * f ω ∂μ := by
  rw [sizeBiased, integral_smul_measure, integral_withDensity_eq_integral_smul hn,
    lintegral_size_eq hni, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le]
  simp [NNReal.smul_def]

include hn hni hpos in
/-- `P_n(s) = E[n; s] / E[n]`. -/
theorem sizeBiased_real (hs : MeasurableSet s) :
    (sizeBiased μ n).real s = (∫ ω in s, (n ω : ℝ) ∂μ) / ∫ ω, (n ω : ℝ) ∂μ := by
  rw [← integral_indicator_one hs, integral_sizeBiased hn hni hpos, div_eq_inv_mul,
    ← integral_indicator hs]
  congr 2
  funext ω
  by_cases hω : ω ∈ s <;> simp [hω]

variable [IsProbabilityMeasure μ]

include hn hni hpos in
/-- **The exact shift of an expectation under size-biasing**:
`E_n[f] - E[f] = cov[f, n] / E[n]`. -/
theorem integral_sizeBiased_sub_integral (hf : Integrable f μ)
    (hfn : Integrable (fun ω => f ω * n ω) μ) :
    ∫ ω, f ω ∂sizeBiased μ n - ∫ ω, f ω ∂μ =
      cov[f, fun ω => (n ω : ℝ); μ] / ∫ ω, (n ω : ℝ) ∂μ := by
  rw [integral_sizeBiased hn hni hpos, covariance_eq_sub_of_integrable hf hni hfn]
  simp only [mul_comm (n _ : ℝ) (f _)]
  field_simp

include hn hni hpos in
/-- **The exact shift of a probability under size-biasing**:
`P_n(s) - P(s) = cov[1_s, n] / E[n]`. -/
theorem sizeBiased_real_sub_real (hs : MeasurableSet s) :
    (sizeBiased μ n).real s - μ.real s =
      cov[s.indicator 1, fun ω => (n ω : ℝ); μ] / ∫ ω, (n ω : ℝ) ∂μ := by
  rw [sizeBiased_real hn hni hpos hs, covariance_indicator_one_left hs hni]
  field_simp

include hn hni hpos in
/-- For an event with `0 < P(s) < 1`: the size-biased probability is larger iff the size is
larger on average on `s` than off it. -/
theorem real_lt_sizeBiased_real_iff_cond (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) :
    μ.real s < (sizeBiased μ n).real s ↔
      ∫ ω, (n ω : ℝ) ∂μ[|sᶜ] < ∫ ω, (n ω : ℝ) ∂μ[|s] := by
  have hc : 0 < μ.real sᶜ := by rw [probReal_compl_eq_one_sub hs]; linarith
  rw [← sub_pos, sizeBiased_real_sub_real hn hni hpos hs, div_pos_iff_of_pos_right hpos,
    covariance_indicator_eq_cond hs hni, mul_pos_iff_of_pos_left (mul_pos h0 hc), sub_pos]

include hn hpos in
/-- **The magnitude bound.** The shift of a probability under size-biasing is at most the
coefficient of variation of the size times the standard deviation of the indicator. -/
theorem abs_sizeBiased_real_sub_real_le (hn2 : MemLp (fun ω => (n ω : ℝ)) 2 μ)
    (hs : MeasurableSet s) :
    |(sizeBiased μ n).real s - μ.real s| ≤
      √Var[fun ω => (n ω : ℝ); μ] / (∫ ω, (n ω : ℝ) ∂μ) * √(μ.real s * (1 - μ.real s)) := by
  rw [sizeBiased_real_sub_real hn (hn2.integrable one_le_two) hpos hs, abs_div, abs_of_pos hpos,
    div_mul_eq_mul_div, ← variance_indicator_one hs, mul_comm]
  gcongr
  exact abs_covariance_le_sqrt_variance_mul (memLp_indicator_one hs 2) hn2

include hn hpos in
/-- **The magnitude bound, uniformly in the event**: the shift is at most half the coefficient
of variation `√Var[n] / E[n]` of the size. -/
theorem abs_sizeBiased_real_sub_real_le_half (hn2 : MemLp (fun ω => (n ω : ℝ)) 2 μ)
    (hs : MeasurableSet s) :
    |(sizeBiased μ n).real s - μ.real s| ≤
      √Var[fun ω => (n ω : ℝ); μ] / (∫ ω, (n ω : ℝ) ∂μ) / 2 := by
  refine (abs_sizeBiased_real_sub_real_le hn hpos hn2 hs).trans ?_
  rw [div_eq_mul_inv _ (2 : ℝ)]
  gcongr
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [sq_nonneg (μ.real s - 1 / 2)]

include hn hni hpos in
/-- If the size is at most `c₁` on `s` and at least `c₀ > c₁` off it, size-biasing lowers the
probability of `s`. -/
theorem sizeBiased_real_lt_real_of_bounds (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) {c₀ c₁ : ℝ} (hc : c₁ < c₀) (hin : ∀ ω ∈ s, (n ω : ℝ) ≤ c₁)
    (hout : ∀ ω ∈ sᶜ, c₀ ≤ n ω) : (sizeBiased μ n).real s < μ.real s := by
  rw [← sub_neg, sizeBiased_real_sub_real hn hni hpos hs]
  refine div_neg_of_neg_of_pos ?_ hpos
  rw [covariance_indicator_one_left hs hni, ← integral_add_compl hs hni]
  have hq : μ.real sᶜ = 1 - μ.real s := probReal_compl_eq_one_sub hs
  have i1 : ∫ ω in s, (n ω : ℝ) ∂μ ≤ c₁ * μ.real s := by
    have := setIntegral_mono_on (μ := μ) hni.integrableOn
      (integrableOn_const (C := c₁) (measure_ne_top _ _)) hs hin
    simpa [mul_comm] using this
  have i2 : c₀ * μ.real sᶜ ≤ ∫ ω in sᶜ, (n ω : ℝ) ∂μ := by
    have := setIntegral_mono_on (μ := μ) (integrableOn_const (C := c₀) (measure_ne_top _ _))
      hni.integrableOn hs.compl hout
    simpa [mul_comm] using this
  rw [hq] at i2
  nlinarith [mul_pos h0 (sub_pos.2 h1), mul_pos (mul_pos h0 (sub_pos.2 h1)) (sub_pos.2 hc)]

/-! ### The size-biased mean of the size: the inspection inequality -/

include hn hpos in
/-- **The size-biased mean of the size** is `E[n] + Var[n] / E[n]`. -/
theorem integral_sizeBiased_self (hn2 : MemLp (fun ω => (n ω : ℝ)) 2 μ) :
    ∫ ω, (n ω : ℝ) ∂sizeBiased μ n =
      ∫ ω, (n ω : ℝ) ∂μ + Var[fun ω => (n ω : ℝ); μ] / ∫ ω, (n ω : ℝ) ∂μ := by
  have h := integral_sizeBiased_sub_integral hn (hn2.integrable one_le_two) hpos
    (hn2.integrable one_le_two) (hn2.integrable_mul hn2)
  rw [covariance_self hn2.aemeasurable] at h
  linarith

include hn hpos in
/-- **The inspection inequality**: the size-biased mean of the size is at least its mean. -/
theorem integral_le_integral_sizeBiased_self (hn2 : MemLp (fun ω => (n ω : ℝ)) 2 μ) :
    ∫ ω, (n ω : ℝ) ∂μ ≤ ∫ ω, (n ω : ℝ) ∂sizeBiased μ n := by
  rw [integral_sizeBiased_self hn hpos hn2]
  exact le_add_of_nonneg_right (div_nonneg (variance_nonneg _ _) hpos.le)

include hn hpos in
/-- The inspection inequality is an equality only when the size has no variance. -/
theorem integral_sizeBiased_self_eq_iff (hn2 : MemLp (fun ω => (n ω : ℝ)) 2 μ) :
    ∫ ω, (n ω : ℝ) ∂sizeBiased μ n = ∫ ω, (n ω : ℝ) ∂μ ↔ Var[fun ω => (n ω : ℝ); μ] = 0 := by
  rw [integral_sizeBiased_self hn hpos hn2, add_eq_left, div_eq_zero_iff]
  simp [hpos.ne']

include hn hni hpos in
/-- A variable that varies together with the size has a larger mean under the size-biased
law. -/
theorem integral_le_integral_sizeBiased_of_monovary (h : Monovary f fun ω => (n ω : ℝ))
    (hf : Integrable f μ) (hfn : Integrable (fun ω => f ω * n ω) μ) :
    ∫ ω, f ω ∂μ ≤ ∫ ω, f ω ∂sizeBiased μ n := by
  rw [← sub_nonneg, integral_sizeBiased_sub_integral hn hni hpos hf hfn]
  exact div_nonneg (covariance_nonneg_of_monovary h hf hni hfn) hpos.le

include hn hni hpos in
/-- **The size-biased size is stochastically larger** (Arratia–Goldstein–Kochman (15)):
`P(n > t) ≤ P_n(n > t)`. -/
theorem real_lt_le_sizeBiased_real_lt (t : ℝ≥0) :
    μ.real {ω | t < n ω} ≤ (sizeBiased μ n).real {ω | t < n ω} := by
  have hs : MeasurableSet {ω | t < n ω} := measurableSet_lt measurable_const hn
  rw [← sub_nonneg, sizeBiased_real_sub_real hn hni hpos hs]
  refine div_nonneg (covariance_nonneg_of_monovary ?_ ((integrable_const (1 : ℝ)).indicator hs)
    hni ?_) hpos.le
  · intro i j hij
    by_cases hi : i ∈ {ω | t < n ω}
    · have hj : j ∈ {ω | t < n ω} := lt_trans hi (by exact_mod_cast hij)
      simp [hi, hj]
    · by_cases hj : j ∈ {ω | t < n ω} <;> simp [hi, hj]
  · have e : (fun ω => {ω | t < n ω}.indicator (1 : Ω → ℝ) ω * (n ω : ℝ)) =
        {ω | t < n ω}.indicator (fun ω => (n ω : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ {ω | t < n ω} <;> simp [hω]
    rw [e]
    exact hni.indicator hs

end Real

/-! ## Examples: inspection, friendship, Berkson

Three textbook "paradoxes" as instances of the identity above.

**Sampling a unit, reporting its group.** If every element `t` of a finite set `T` belongs to a
group `π t`, the group of a uniformly random element is the size-biased law of a uniformly random
group, with the group's cardinality as its size (`map_unif_eq_sizeBiased`). Arratia and
Goldstein's cafeteria (§2): ask the *students* how many sat at their table and you get the
size-biased law of the table size.

* **Inspection / waiting-time paradox** (`inspection_mean`, `inspection_wait`): the interval of a
  finite timetable that covers a uniformly random slot has expected length
  `E[ℓ] + Var[ℓ] / E[ℓ]`; the expected wait to its end is half of that plus half a slot. This is
  the finite timetable version (Arratia–Goldstein §1, after Feller, is for a Poisson process).
* **Friendship paradox** (Feld 1991; `feld_mean`, `feld_mean_eq_sum_sq`): the person at the far
  end of a uniformly random tie has `E[d] + Var[d] / E[d]` friends on average. **Feld's "always
  greater" is "at least, with equality iff every person has the same number of friends"**
  (`feld_mean_eq_iff`; abstract p. 1464 says "always greater", the body p. 1470 "always at least
  as great"). The individual-level form, Feld's note 6 (`card_dart_le_sum_degree_div`,
  `sum_degree_le_sum_mean_neighbor_degree`, by AM–GM over the ties), is not an instance of the
  identity. Feld's conjectured maximum `mean + 2 variance/mean` (note 7) is not formalised.
* **Berkson's paradox** (`berkson`, `berkson_neg_iff`): two independent events are negatively
  correlated among the cases in which at least one occurs, with covariance exactly
  `- P(A) P(B) (1 - P(A ∪ B)) / P(A ∪ B)²`. By `sizeBiased_indicator_one`, that selection is
  the size bias with size `1_{A ∪ B}`. -/

section Examples

open Finset

/-! ### Sampling a unit, reporting its group -/

section Fibre

variable {T I : Type*} [Fintype T] [Nonempty T] [Fintype I] [Nonempty I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The number of elements in the group `i`, as a size. -/
def fibreCard (π : T → I) (i : I) : ℝ≥0 := (#{t | π t = i} : ℕ)

omit [Nonempty T] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem sum_fibreCard (π : T → I) : ∑ i, (fibreCard π i : ℝ) = Fintype.card T := by
  have h := Finset.card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) fun _ _ =>
    mem_univ _
  simp only [fibreCard, NNReal.coe_natCast]
  rw [← Nat.cast_sum, ← h, Finset.card_univ]

omit [Nonempty T] [Nonempty I] in
theorem integral_fibreCard (π : T → I) :
    ∫ i, (fibreCard π i : ℝ) ∂unif I = Fintype.card T / Fintype.card I := by
  rw [integral_unif, sum_fibreCard]

theorem integral_fibreCard_pos (π : T → I) : 0 < ∫ i, (fibreCard π i : ℝ) ∂unif I := by
  rw [integral_fibreCard]
  positivity

omit [Nonempty T] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem sum_comp_eq_sum_fibreCard_mul (π : T → I) (g : I → ℝ) :
    ∑ t, g (π t) = ∑ i, (fibreCard π i : ℝ) * g i := by
  rw [← Finset.sum_fiberwise (s := univ) (g := π)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], Finset.sum_const,
    nsmul_eq_mul]
  simp [fibreCard]

/-- **Sampling a unit, reporting its group**: the average over the elements `t` of a quantity
`g` of their group is the size-biased average of `g` over the groups. -/
theorem sum_comp_div_card_eq_integral_sizeBiased (π : T → I) (g : I → ℝ) :
    (∑ t, g (π t)) / Fintype.card T = ∫ i, g i ∂sizeBiased (unif I) (fibreCard π) := by
  rw [integral_sizeBiased .of_discrete .of_finite (integral_fibreCard_pos π),
    integral_fibreCard, integral_unif, sum_comp_eq_sum_fibreCard_mul]
  field_simp

/-- **Sampling a unit, reporting its group**, as an identity of laws: the group of a uniformly
random element has the size-biased law of a uniformly random group. -/
theorem map_unif_eq_sizeBiased [MeasurableSpace T] [MeasurableSingletonClass T] (π : T → I) :
    (unif T).map π = sizeBiased (unif I) (fibreCard π) := by
  have := isProbabilityMeasure_sizeBiased' (μ := unif I) (n := fibreCard π) .of_finite
    (integral_fibreCard_pos π)
  refine Measure.ext_of_singleton fun i => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change ((unif T).map π).real {i} = (sizeBiased (unif I) (fibreCard π)).real {i}
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton i),
    sizeBiased_real .of_discrete .of_finite (integral_fibreCard_pos π) (measurableSet_singleton i),
    integral_fibreCard, ← integral_indicator_one (.of_discrete),
    ← integral_indicator (measurableSet_singleton i), integral_unif, integral_unif]
  have h1 : ∑ t, (π ⁻¹' {i}).indicator (1 : T → ℝ) t = fibreCard π i := by
    simp [Set.indicator, fibreCard, Finset.sum_boole]
  have h2 : ∑ j, ({i} : Set I).indicator (fun j => (fibreCard π j : ℝ)) j = fibreCard π i := by
    simp [Set.indicator]
  rw [h1, h2]
  field_simp

end Fibre

/-! ### The inspection paradox -/

section Inspection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] (ℓ : ι → ℕ)

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem fibreCard_sigma_fst (i : ι) :
    fibreCard (fun t : Σ i, Fin (ℓ i) => t.1) i = ℓ i := by
  have : ({t | t.1 = i} : Finset (Σ i, Fin (ℓ i))) = univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨j, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨k, rfl⟩
    · rintro ⟨k', h⟩
      exact (congrArg Sigma.fst h).symm
  simp [fibreCard, this]

variable (hℓ : 0 < ∑ i, ℓ i)

omit [DecidableEq ι] in
include hℓ in
theorem integral_length_pos : 0 < ∫ i, ((ℓ i : ℝ≥0) : ℝ) ∂unif ι := by
  rw [integral_unif]
  simp only [NNReal.coe_natCast]
  have : (0 : ℝ) < ∑ i, (ℓ i : ℝ) := by exact_mod_cast hℓ
  positivity

include hℓ in
/-- **The inspection paradox.** In a timetable of intervals of lengths `ℓ i`, the interval that
covers a uniformly random time slot has expected length `E[ℓ] + Var[ℓ] / E[ℓ]`, where `E` and
`Var` are over a uniformly random interval. -/
theorem inspection_mean :
    (∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) =
      ∫ i, (ℓ i : ℝ) ∂unif ι + Var[fun i => (ℓ i : ℝ); unif ι] / ∫ i, (ℓ i : ℝ) ∂unif ι := by
  have : Nonempty (Σ i, Fin (ℓ i)) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hℓ.ne'
    exact ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩⟩
  have h := sum_comp_div_card_eq_integral_sizeBiased (fun t : Σ i, Fin (ℓ i) => t.1)
    (fun i => ((ℓ i : ℝ≥0) : ℝ))
  have hfc : fibreCard (fun t : Σ i, Fin (ℓ i) => t.1) = fun i => (ℓ i : ℝ≥0) :=
    funext (fibreCard_sigma_fst ℓ)
  rw [hfc, integral_sizeBiased_self (n := fun i => (ℓ i : ℝ≥0)) .of_discrete
    (integral_length_pos ℓ hℓ) .of_discrete] at h
  simpa using h

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- **The waiting-time paradox.** From a uniformly random time slot, the expected wait to the
end of the current interval (counting the current slot) is half the expected length of the
covering interval plus half a slot, so it exceeds `(E[ℓ] + 1) / 2` by `Var[ℓ] / (2 E[ℓ])`. -/
theorem inspection_wait :
    (∑ t : Σ i, Fin (ℓ i), ((ℓ t.1 : ℝ) - (t.2 : ℕ))) / ∑ i, (ℓ i : ℝ) =
      ((∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) +
        (∑ i, (ℓ i : ℝ)) / ∑ i, (ℓ i : ℝ)) / 2 := by
  have gauss : ∀ m : ℕ, ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  have key : ∀ m : ℕ, ∑ k : Fin m, ((m : ℝ) - (k : ℕ)) = ((m : ℝ) * m + m) / 2 := by
    intro m
    rw [Fin.sum_univ_eq_sum_range (fun k => (m : ℝ) - (k : ℝ)) m, Finset.sum_sub_distrib,
      Finset.sum_const, card_range, nsmul_eq_mul, gauss]
    ring
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← add_div, ← Finset.sum_add_distrib, ← Finset.sum_div]
  ring

end Inspection

/-! ### The friendship paradox -/

section Friendship

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

omit [Nonempty V] in
theorem fibreCard_dart_snd (v : V) : fibreCard (fun d : G.Dart => d.snd) v = G.degree v := by
  have h : #{d : G.Dart | d.snd = v} = #{d : G.Dart | d.fst = v} :=
    Finset.card_equiv SimpleGraph.Dart.symm_involutive.toPerm fun d => by simp
  simp [fibreCard, h, G.dart_fst_fiber_card_eq_degree]

omit [Nonempty V] in
/-- Feld's formula: the mean number of friends of the person at the far end of a friendship tie
is `∑ d² / ∑ d`. -/
theorem feld_mean_eq_sum_sq :
    (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart =
      (∑ v, (G.degree v : ℝ) ^ 2) / ∑ v, (G.degree v : ℝ) := by
  rw [sum_comp_eq_sum_fibreCard_mul (fun d : G.Dart => d.snd) (fun v => (G.degree v : ℝ)),
    G.dart_card_eq_sum_degrees]
  simp [fibreCard_dart_snd, sq]

variable [MeasurableSpace V] [MeasurableSingletonClass V] (hG : 0 < ∑ v, G.degree v)

omit [DecidableEq V] in
include hG in
theorem integral_degree_pos : 0 < ∫ v, ((G.degree v : ℝ≥0) : ℝ) ∂unif V := by
  rw [integral_unif]
  simp only [NNReal.coe_natCast]
  have : (0 : ℝ) < ∑ v, (G.degree v : ℝ) := by exact_mod_cast hG
  positivity

include hG in
/-- **The friendship paradox** (Feld 1991). The person at the far end of a uniformly random
friendship tie has `E[d] + Var[d] / E[d]` friends on average, where `E` and `Var` are over a
uniformly random person. -/
theorem feld_mean :
    (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart =
      ∫ v, (G.degree v : ℝ) ∂unif V +
        Var[fun v => (G.degree v : ℝ); unif V] / ∫ v, (G.degree v : ℝ) ∂unif V := by
  have : Nonempty G.Dart := by
    rw [← Fintype.card_pos_iff, G.dart_card_eq_sum_degrees]
    exact hG
  have h := sum_comp_div_card_eq_integral_sizeBiased (fun d : G.Dart => d.snd)
    (fun v => ((G.degree v : ℝ≥0) : ℝ))
  rw [G.dart_card_eq_sum_degrees] at h
  have hfc : fibreCard (fun d : G.Dart => d.snd) = fun v => (G.degree v : ℝ≥0) :=
    funext (fibreCard_dart_snd G)
  rw [hfc, integral_sizeBiased_self (n := fun v => (G.degree v : ℝ≥0)) .of_discrete
    (integral_degree_pos G hG) .of_discrete] at h
  rw [G.dart_card_eq_sum_degrees]
  simpa using h

include hG in
/-- Equality holds in the friendship paradox exactly when the number of friends has no
variance. -/
theorem feld_mean_eq_iff :
    (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart = ∫ v, (G.degree v : ℝ) ∂unif V ↔
      Var[fun v => (G.degree v : ℝ); unif V] = 0 := by
  have := integral_degree_pos G hG
  simp only [NNReal.coe_natCast] at this
  rw [feld_mean G hG, add_eq_left, div_eq_zero_iff]
  simp [this.ne']

omit [Nonempty V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The individual-level friendship paradox, over ties: the ratio "friend's number of friends
over one's own" averages to at least `1` over the friendship ties. -/
theorem card_dart_le_sum_degree_div :
    (Fintype.card G.Dart : ℝ) ≤ ∑ d : G.Dart, (G.degree d.snd : ℝ) / G.degree d.fst := by
  have hpos : ∀ d : G.Dart, (0 : ℝ) < G.degree d.fst ∧ (0 : ℝ) < G.degree d.snd := fun d =>
    ⟨by exact_mod_cast (G.degree_pos_iff_exists_adj d.fst).2 ⟨d.snd, d.adj⟩,
      by exact_mod_cast (G.degree_pos_iff_exists_adj d.snd).2 ⟨d.fst, d.adj.symm⟩⟩
  have hsymm : ∑ d : G.Dart, (G.degree d.snd : ℝ) / G.degree d.fst =
      ∑ d : G.Dart, (G.degree d.fst : ℝ) / G.degree d.snd :=
    Equiv.sum_comp SimpleGraph.Dart.symm_involutive.toPerm
      (fun d : G.Dart => (G.degree d.fst : ℝ) / G.degree d.snd)
  have h2 : ∑ _d : G.Dart, (2 : ℝ) ≤
      ∑ d : G.Dart, ((G.degree d.snd : ℝ) / G.degree d.fst +
        (G.degree d.fst : ℝ) / G.degree d.snd) := by
    refine Finset.sum_le_sum fun d _ => ?_
    obtain ⟨h1, h2⟩ := hpos d
    rw [div_add_div _ _ h1.ne' h2.ne', le_div_iff₀ (mul_pos h1 h2)]
    nlinarith [sq_nonneg ((G.degree d.snd : ℝ) - G.degree d.fst)]
  rw [Finset.sum_add_distrib, ← hsymm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

omit [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- **The individual-level friendship paradox.** The sum over people of the mean number of
friends of their friends is at least the sum of the numbers of friends (people without friends
contribute `0` to both sides). -/
theorem sum_degree_le_sum_mean_neighbor_degree :
    ∑ v, (G.degree v : ℝ) ≤ ∑ v, (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / G.degree v := by
  have h := card_dart_le_sum_degree_div G
  rw [G.dart_card_eq_sum_degrees, Nat.cast_sum] at h
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise (s := univ) (g := fun d : G.Dart => d.fst)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [G.dart_fst_fiber v, Finset.sum_image fun _ _ _ _ h => G.dartOfNeighborSet_injective v h,
    Finset.sum_div]
  simp only [SimpleGraph.dartOfNeighborSet]
  rw [← Finset.sum_coe_sort (G.neighborFinset v) fun u => (G.degree u : ℝ) / G.degree v]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by simp) _ _ fun _ => rfl

end Friendship

/-! ### An instance: the star with three leaves -/

/-- The star: person `0` is friends with `1`, `2`, `3`, who have no other friends. -/
def star : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a _ => a = 0

instance : DecidableRel star.Adj := fun a b => by
  unfold star
  simp only [SimpleGraph.fromRel_adj]
  infer_instance

theorem degree_star : ∀ v, star.degree v = if v = 0 then 3 else 1 := by decide

/-- In the star, a person has `3/2` friends on average, and the person at the far end of a
friendship tie has `2`. -/
theorem feld_star :
    (∑ v, (star.degree v : ℝ)) / 4 = 3 / 2 ∧
      (∑ d : star.Dart, (star.degree d.snd : ℝ)) / Fintype.card star.Dart = 2 := by
  rw [feld_mean_eq_sum_sq]
  simp [Fin.sum_univ_four, degree_star]
  norm_num

/-! ### Berkson's paradox -/

section Berkson

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem cond_real {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  simp [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- **Berkson's paradox, exactly.** If `A` and `B` are independent, then among the cases in
which at least one of them occurs their covariance is
`- P(A) P(B) (1 - P(A ∪ B)) / P(A ∪ B)²`. -/
theorem berkson (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : μ.real (A ∩ B) = μ.real A * μ.real B) (hU : μ.real (A ∪ B) ≠ 0) :
    cov[A.indicator 1, B.indicator 1; μ[|A ∪ B]] =
      -(μ.real A * μ.real B * (1 - μ.real (A ∪ B)) / μ.real (A ∪ B) ^ 2) := by
  have hU0 : μ (A ∪ B) ≠ 0 := fun h => hU (by simp [Measure.real, h])
  have := cond_isProbabilityMeasure hU0
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) μ[|A ∪ B] :=
    (integrable_const (1 : ℝ)).indicator hB
  rw [covariance_indicator_one_left hA hi, integral_indicator_one hB,
    integral_indicator_one hB, measureReal_restrict_apply hB, cond_real (hA.union hB),
    cond_real (hA.union hB), cond_real (hA.union hB),
    show (A ∪ B) ∩ (B ∩ A) = A ∩ B by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto,
    Set.inter_eq_self_of_subset_right Set.subset_union_left,
    Set.inter_eq_self_of_subset_right Set.subset_union_right, hAB]
  field_simp
  ring

/-- **Berkson's paradox.** Two independent events are negatively correlated given that at least
one occurs, iff both have positive probability and the selection is not almost sure. -/
theorem berkson_neg_iff (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : μ.real (A ∩ B) = μ.real A * μ.real B) (hU : μ.real (A ∪ B) ≠ 0) :
    cov[A.indicator 1, B.indicator 1; μ[|A ∪ B]] < 0 ↔
      0 < μ.real A ∧ 0 < μ.real B ∧ μ.real (A ∪ B) < 1 := by
  rw [berkson hA hB hAB hU, neg_lt_zero]
  have hU' : 0 < μ.real (A ∪ B) ^ 2 := by positivity
  have h1 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  rw [div_pos_iff_of_pos_right hU']
  constructor
  · intro h
    have hA0 : μ.real A ≠ 0 := fun h0 => by simp [h0] at h
    have hB0 : μ.real B ≠ 0 := fun h0 => by simp [h0] at h
    have hU1 : μ.real (A ∪ B) ≠ 1 := fun h0 => by simp [h0] at h
    exact ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0),
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0), lt_of_le_of_ne h1 hU1⟩
  · rintro ⟨h1, h2, h3⟩
    exact mul_pos (mul_pos h1 h2) (sub_pos.2 h3)

end Berkson

end Examples

end SOA.Stream
