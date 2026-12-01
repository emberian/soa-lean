import SOA.Stream.Covariance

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
  `E_n[f] - E[f] = cov[f, n] / E[n]`.
* `sizeBiased_real_sub_real`, `real_lt_sizeBiased_real_iff`, `sizeBiased_real_eq_real_iff`,
  `sizeBiased_real_lt_real_iff`: for an event `s`,
  `P_n(s) - P(s) = cov[1_s, n] / E[n]`; the shift has the sign of the covariance.
* `sizeBiased_real_sub_real_eq_cond`, `real_lt_sizeBiased_real_iff_cond`:
  `P_n(s) - P(s) = P(s) (1 - P(s)) (E[n | s] - E[n | sᶜ]) / E[n]`: the shift is positive iff the
  size is larger on average on `s` than off it.
* `sizeBiased_real_eq_real_mul`, `sizeBiased_real_div`: the Bayes-factor form,
  `P_n(s) = P(s) E[n | s] / E[n]`; the odds of `s` are multiplied by `E[n | s] / E[n | sᶜ]`.
* `abs_sizeBiased_real_sub_real_le`, `abs_sizeBiased_real_sub_real_le_half`: **the magnitude
  bound** (Cauchy–Schwarz): `|P_n(s) - P(s)| ≤ (√Var[n] / E[n]) * √(P(s) (1 - P(s)))`, which is
  at most half the coefficient of variation of the size.
* `cond_sizeBiased`, `sizeBiased_indicator`: conditioning commutes with size-biasing, and both
  are size-biasing by the truncated size: `(sizeBiased μ n)[|e] = sizeBiased μ[|e] n
  = sizeBiased μ (e.indicator n)`. With `n = 1` (`sizeBiased_indicator_one`): conditioning on an
  event *is* size-biasing by its indicator, so a selection effect is a size bias.
* `cond_sizeBiased_real_sub_real`, `abs_cond_sizeBiased_real_sub_real_le_half`: the shift and
  its bound given evidence `e`:
  `P_n(s | e) - P(s | e) = cov[1_s, n | e] / E[n | e]`.
* `integral_sizeBiased_self`, `integral_le_integral_sizeBiased_self`,
  `integral_sizeBiased_self_eq_iff`: the size-biased mean of the size is
  `E[n] + Var[n] / E[n]` (AGK (14) with `n = 1`), at least `E[n]`, with equality iff
  `Var[n] = 0`.
* `integral_le_integral_sizeBiased_of_monovary`, `real_lt_le_sizeBiased_real_lt`: `X ≤_st X*`
  (AGK (15)).
* `real_lt_sizeBiased_real_of_bounds`, `sizeBiased_real_lt_real_of_bounds`: a size that is
  larger (smaller) everywhere on `s` than off it raises (lowers) the probability of `s`.
* `sizeBiased_smul`, `sizeBiased_const`, `sizeBiased_add`, `sizeBiased_mix`: the size-biased
  law does not see a constant factor of the size, and size-biasing by a sum is a mixture of the two size-biased laws with weights
  proportional to the mean sizes (AGK §2.2.6).

## Fidelity

* **Source.** Arratia, Goldstein, Kochman (9): "`E g(X*) = E(X g(X)) / E X`"; (14):
  "`E(X*)ⁿ = E Xⁿ⁺¹ / E X`"; (15): "`P(X* > t) ≥ P(X > t)`". Here the size is a function `n` on
  an arbitrary probability space rather than the identity on `[0, ∞)`, so that one can ask
  about another variable (the event `s`); their `X*` is `(sizeBiased μ n).map n`.
* **Assumed.** `μ` is a probability measure, `n` is measurable with `0 < E[n] < ∞`. The bound
  needs `n ∈ L²`. Nothing else.
* **Negative tests.** `sizeBiased_real_eq_real_iff`: no shift iff the covariance vanishes (in
  particular for an event independent of the size, `sizeBiased_real_eq_real_of_indepFun`).
  `integral_sizeBiased_self_eq_iff`: the inspection inequality is an equality only for a
  constant size.
* **Non-vacuity.** `SOA.Stream.SizeBiasParadoxes` instantiates everything on finite timetables
  and graphs.

## References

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
/-- The size-biased probability of `s` is larger iff `s` is positively correlated with the
size. -/
theorem real_lt_sizeBiased_real_iff (hs : MeasurableSet s) :
    μ.real s < (sizeBiased μ n).real s ↔ 0 < cov[s.indicator 1, fun ω => (n ω : ℝ); μ] := by
  rw [← sub_pos, sizeBiased_real_sub_real hn hni hpos hs, div_pos_iff_of_pos_right hpos]

include hn hni hpos in
/-- The size-biased probability of `s` is smaller iff `s` is negatively correlated with the
size. -/
theorem sizeBiased_real_lt_real_iff (hs : MeasurableSet s) :
    (sizeBiased μ n).real s < μ.real s ↔ cov[s.indicator 1, fun ω => (n ω : ℝ); μ] < 0 := by
  rw [← sub_neg, sizeBiased_real_sub_real hn hni hpos hs]
  exact ⟨fun h => by
    by_contra h'
    exact absurd h (not_lt.2 (div_nonneg (not_lt.1 h') hpos.le)),
    fun h => div_neg_of_neg_of_pos h hpos⟩

include hn hni hpos in
/-- **No shift iff no correlation.** -/
theorem sizeBiased_real_eq_real_iff (hs : MeasurableSet s) :
    (sizeBiased μ n).real s = μ.real s ↔ cov[s.indicator 1, fun ω => (n ω : ℝ); μ] = 0 := by
  rw [← sub_eq_zero, sizeBiased_real_sub_real hn hni hpos hs, div_eq_zero_iff]
  simp [hpos.ne']

include hn hni hpos in
/-- An event that is independent of the size keeps its probability. -/
theorem sizeBiased_real_eq_real_of_indepFun (hs : MeasurableSet s)
    (h : IndepFun (s.indicator (1 : Ω → ℝ)) (fun ω => (n ω : ℝ)) μ) :
    (sizeBiased μ n).real s = μ.real s := by
  have hi : Integrable (s.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  rw [sizeBiased_real_eq_real_iff hn hni hpos hs, covariance_eq_sub_of_integrable hi hni]
  · rw [h.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable hni.aestronglyMeasurable]
    exact sub_self _
  · have e : (fun ω => s.indicator (1 : Ω → ℝ) ω * (n ω : ℝ)) =
        s.indicator (fun ω => (n ω : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [e]
    exact hni.indicator hs

include hn hni hpos in
/-- **The shift as a difference of conditional mean sizes**:
`P_n(s) - P(s) = P(s) (1 - P(s)) (E[n | s] - E[n | sᶜ]) / E[n]`. -/
theorem sizeBiased_real_sub_real_eq_cond (hs : MeasurableSet s) :
    (sizeBiased μ n).real s - μ.real s =
      μ.real s * μ.real sᶜ * (∫ ω, (n ω : ℝ) ∂μ[|s] - ∫ ω, (n ω : ℝ) ∂μ[|sᶜ]) /
        ∫ ω, (n ω : ℝ) ∂μ := by
  rw [sizeBiased_real_sub_real hn hni hpos hs, covariance_indicator_eq_cond hs hni]

include hn hni hpos in
/-- For an event with `0 < P(s) < 1`: the size-biased probability is larger iff the size is
larger on average on `s` than off it. -/
theorem real_lt_sizeBiased_real_iff_cond (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) :
    μ.real s < (sizeBiased μ n).real s ↔
      ∫ ω, (n ω : ℝ) ∂μ[|sᶜ] < ∫ ω, (n ω : ℝ) ∂μ[|s] := by
  have hc : 0 < μ.real sᶜ := by rw [probReal_compl_eq_one_sub hs]; linarith
  rw [real_lt_sizeBiased_real_iff hn hni hpos hs, covariance_indicator_eq_cond hs hni,
    mul_pos_iff_of_pos_left (mul_pos h0 hc), sub_pos]

include hn hni hpos in
/-- **Bayes-factor form**: `P_n(s) = P(s) E[n | s] / E[n]`. -/
theorem sizeBiased_real_eq_real_mul (hs : MeasurableSet s) :
    (sizeBiased μ n).real s =
      μ.real s * (∫ ω, (n ω : ℝ) ∂μ[|s]) / ∫ ω, (n ω : ℝ) ∂μ := by
  rw [sizeBiased_real hn hni hpos hs, real_mul_integral_cond]

include hn hni hpos in
/-- **Odds form**: size-biasing multiplies the odds of `s` by the ratio of the conditional mean
sizes, `E[n | s] / E[n | sᶜ]`. -/
theorem sizeBiased_real_div (hs : MeasurableSet s) :
    (sizeBiased μ n).real s / (sizeBiased μ n).real sᶜ =
      μ.real s / μ.real sᶜ * ((∫ ω, (n ω : ℝ) ∂μ[|s]) / ∫ ω, (n ω : ℝ) ∂μ[|sᶜ]) := by
  rw [sizeBiased_real_eq_real_mul hn hni hpos hs, sizeBiased_real_eq_real_mul hn hni hpos hs.compl,
    div_div_div_cancel_right₀ hpos.ne', mul_div_mul_comm]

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
/-- If the size is at least `c₁` on `s` and at most `c₀ < c₁` off it, size-biasing raises the
probability of `s`. -/
theorem real_lt_sizeBiased_real_of_bounds (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) {c₀ c₁ : ℝ} (hc : c₀ < c₁) (hin : ∀ ω ∈ s, c₁ ≤ n ω)
    (hout : ∀ ω ∈ sᶜ, (n ω : ℝ) ≤ c₀) : μ.real s < (sizeBiased μ n).real s := by
  rw [real_lt_sizeBiased_real_iff hn hni hpos hs, covariance_indicator_one_left hs hni,
    ← integral_add_compl hs hni]
  have hq : μ.real sᶜ = 1 - μ.real s := probReal_compl_eq_one_sub hs
  have i1 : c₁ * μ.real s ≤ ∫ ω in s, (n ω : ℝ) ∂μ := by
    have := setIntegral_mono_on (μ := μ) (integrableOn_const (C := c₁) (measure_ne_top _ _))
      hni.integrableOn hs hin
    simpa [mul_comm] using this
  have i2 : ∫ ω in sᶜ, (n ω : ℝ) ∂μ ≤ c₀ * μ.real sᶜ := by
    have := setIntegral_mono_on (μ := μ) hni.integrableOn
      (integrableOn_const (C := c₀) (measure_ne_top _ _)) hs.compl hout
    simpa [mul_comm] using this
  rw [hq] at i2
  nlinarith [mul_pos h0 (sub_pos.2 h1), mul_pos (mul_pos h0 (sub_pos.2 h1)) (sub_pos.2 hc)]

include hn hni hpos in
/-- If the size is at most `c₁` on `s` and at least `c₀ > c₁` off it, size-biasing lowers the
probability of `s`. -/
theorem sizeBiased_real_lt_real_of_bounds (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) {c₀ c₁ : ℝ} (hc : c₁ < c₀) (hin : ∀ ω ∈ s, (n ω : ℝ) ≤ c₁)
    (hout : ∀ ω ∈ sᶜ, c₀ ≤ n ω) : (sizeBiased μ n).real s < μ.real s := by
  rw [sizeBiased_real_lt_real_iff hn hni hpos hs, covariance_indicator_one_left hs hni,
    ← integral_add_compl hs hni]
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

/-! ### The shift given evidence -/

include hn hni in
/-- **The exact shift given evidence `e`**:
`P_n(s | e) - P(s | e) = cov[1_s, n | e] / E[n | e]`. -/
theorem cond_sizeBiased_real_sub_real (he : MeasurableSet e) (hs : MeasurableSet s)
    (hpos : 0 < ∫ ω in e, (n ω : ℝ) ∂μ) :
    ((sizeBiased μ n)[|e]).real s - (μ[|e]).real s =
      cov[s.indicator 1, fun ω => (n ω : ℝ); μ[|e]] / ∫ ω, (n ω : ℝ) ∂μ[|e] := by
  have he0 : μ e ≠ 0 := fun h => by
    rw [Measure.restrict_eq_zero.2 h, integral_zero_measure] at hpos
    exact lt_irrefl _ hpos
  have hre : 0 < μ.real e := ENNReal.toReal_pos he0 (measure_ne_top _ _)
  have hposμ : 0 < ∫ ω, (n ω : ℝ) ∂μ :=
    hpos.trans_le (setIntegral_le_integral hni (ae_of_all _ fun ω => (n ω).coe_nonneg))
  have hpos' : 0 < ∫ ω, (n ω : ℝ) ∂μ[|e] := by
    rw [integral_cond_eq]
    exact mul_pos (inv_pos.2 hre) hpos
  have := cond_isProbabilityMeasure he0
  rw [cond_sizeBiased he (lintegral_size_ne_zero hni hposμ) (lintegral_size_ne_top hni) he0
    (measure_ne_top _ _)]
  exact sizeBiased_real_sub_real hn (integrable_cond hni e) hpos' hs

include hn in
/-- **The magnitude bound given evidence `e`**: the shift is at most half the coefficient of
variation of the size given `e`. -/
theorem abs_cond_sizeBiased_real_sub_real_le_half (hn2 : MemLp (fun ω => (n ω : ℝ)) 2 μ)
    (he : MeasurableSet e) (hs : MeasurableSet s) (hpos : 0 < ∫ ω in e, (n ω : ℝ) ∂μ) :
    |((sizeBiased μ n)[|e]).real s - (μ[|e]).real s| ≤
      √Var[fun ω => (n ω : ℝ); μ[|e]] / (∫ ω, (n ω : ℝ) ∂μ[|e]) / 2 := by
  have hni := hn2.integrable one_le_two
  have he0 : μ e ≠ 0 := fun h => by
    rw [Measure.restrict_eq_zero.2 h, integral_zero_measure] at hpos
    exact lt_irrefl _ hpos
  have hre : 0 < μ.real e := ENNReal.toReal_pos he0 (measure_ne_top _ _)
  have hposμ : 0 < ∫ ω, (n ω : ℝ) ∂μ :=
    hpos.trans_le (setIntegral_le_integral hni (ae_of_all _ fun ω => (n ω).coe_nonneg))
  have hpos' : 0 < ∫ ω, (n ω : ℝ) ∂μ[|e] := by
    rw [integral_cond_eq]
    exact mul_pos (inv_pos.2 hre) hpos
  have := cond_isProbabilityMeasure he0
  have hn2' : MemLp (fun ω => (n ω : ℝ)) 2 μ[|e] :=
    (hn2.restrict e).smul_measure (ENNReal.inv_ne_top.2 he0)
  rw [cond_sizeBiased he (lintegral_size_ne_zero hni hposμ) (lintegral_size_ne_top hni) he0
    (measure_ne_top _ _)]
  exact abs_sizeBiased_real_sub_real_le_half hn hpos' hn2' hs

end Real

end SOA.Stream
