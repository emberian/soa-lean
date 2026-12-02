import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import SOA.Stream.Covariance

set_option autoImplicit false

/-!
# Sign rules for association: one path, two paths, and positive association

When is the sign of the correlation of `X` and `Y` the product of the signs along the path that
links them?

## One mediating event (exact)

For an event `s` with `0 < P(s) < 1`, `covariance_eq_withinCov_add_betweenCov` splits

`cov[X, Y] = withinCov + betweenCov`,

where `betweenCov = cov[1_s, X] * cov[1_s, Y] / Var[1_s]` is carried by the path `X — s — Y` and
`withinCov = P(s) cov[X, Y | s] + P(sᶜ) cov[X, Y | sᶜ]` is everything else (a direct effect, a
second path, a confounder).

* `sign_betweenCov`: the path term has sign `sign cov[1_s, X] * sign cov[1_s, Y]`.
* `sign_covariance_of_withinCov_eq_zero`: **the sign rule for a single path.** If `X` and `Y`
  are uncorrelated within both strata of `s`, then
  `sign cov[X, Y] = sign cov[1_s, X] * sign cov[1_s, Y]`.
* `sign_covariance_of_abs_withinCov_lt`: the same conclusion when `|withinCov| < |betweenCov|`.
  This is what "the main first-order effect" has to mean for the sign rule to be valid.
* `covariance_neg_of_betweenCov_lt`, `Reversal.reversal`: it is sharp. If
  `betweenCov < -withinCov` the covariance is negative although the path term is positive; the
  example has two paths of opposite sign (Simpson's reversal).
* `sign_covariance_indicator_of_condIndep`: for three events `A — s — B` with `A` and `B`
  conditionally independent given `s` and given `sᶜ` (Wellman's binary chain, Definition 3.3
  and Theorem 4.2), the sign rule holds, with the exact value `covariance_indicator_chain`.

## A chain of stochastically monotone kernels (Wellman's `S⁺`, `S⁻`)

`StochLE ν ν'` is first-order stochastic dominance (upper sets have more mass). A kernel is
`IsStochMonotone` (Wellman's `S⁺`, Definition 3.4) if a larger input gives a dominating law, and
`IsStochAntitone` (`S⁻`) in the opposite case.

* `IsStochMonotone.comp`, `IsStochAntitone.comp_antitone`, `IsStochMonotone.comp_antitone`,
  `IsStochAntitone.comp_monotone`: **signs multiply along a chain** (Wellman's Theorem 4.2).
* `covariance_compProd_nonneg`, `covariance_compProd_nonpos`: if `B` is drawn from a monotone
  (antitone) kernel at `A`, then increasing functions of `A` and of `B` have nonnegative
  (nonpositive) covariance, whatever the law of `A`.

## Positive association (Harris, FKG)

* `fkg_real`: the FKG inequality (Mathlib's `fkg`) for monotone functions of any sign.
* `harris`, `harris_antitone`, `harris_expectation`: **Harris's inequality.** Increasing
  functions of independent linearly ordered factors are nonnegatively correlated.
* `not_fkg_of_exactlyOne`: without log-supermodularity it fails (weights on "exactly one of two
  good traits").

## Fidelity

* **Wellman (1990), Theorem 4.2**: "`S^δ₁(a, b, G) ∧ S^δ₂(b, c, G) ∧ S⁰(a, c, G) ⇒
  S^{δ₁⊗δ₂}(a, c, red(b, G))`". Proved for kernels on arbitrary measurable preorders in the
  four sign cases with `δᵢ ∈ {+, −}`; `S⁰(a, c)` is the Markov chain (the composition `η ∘ₖ κ`).
  His network semantics (contexts `x` of other predecessors, the graph operations `red`, `rev`)
  and Theorem 4.3 in its FSD form (`⊕` for a parallel direct influence) are not formalised;
  the quantitative version of `⊕` is `covariance_eq_withinCov_add_betweenCov` with
  `covariance_nonneg_of_withinCov_nonneg`, and `Reversal.reversal` is the case `+ ⊕ − = ?`.
* **Carter (2024)** shows that FSD influence is not symmetric for non-binary variables, so
  the sign-preserving arc reversal (Wellman's Theorem 4.4 (2), as used by the later inference
  algorithms) fails beyond the binary case. The conclusions here are
  about covariance, which is symmetric, so they may be read against the causal arrow
  (inferring pain tolerance from tattoos); `IsStochMonotone` itself is not claimed to reverse.
* **Assumed.** Bounded measurable test functions in the kernel results; a linear order on the
  first variable in `covariance_compProd_nonneg` (two increasing functions on a partial order
  need not vary together).
* **Excluded.** Strict positivity: every inequality here is weak, and an independent pair has
  covariance `0`. Only the exact one-event rule gives a strict sign.

## References

* M. P. Wellman, *Fundamental concepts of qualitative probabilistic networks*, Artificial
  Intelligence 44 (1990) 257–303, doi:10.1016/0004-3702(90)90026-V. Read: §§3–4 and, of
  Appendix A, the proof of Theorem 4.2.
* J. S. Carter, *A note on incorrect inferences in non-binary qualitative probabilistic
  networks*, arXiv:2208.09344 (v3, 2024). Read: §§1–4.
* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960) 13–20; C. M. Fortuin, P. W. Kasteleyn, J. Ginibre,
  *Correlation inequalities on some partially ordered sets*, Comm. Math. Phys. 22 (1971)
  89–103. Not obtained; the statements are those of Mathlib's
  `Mathlib.Combinatorics.SetFamily.FourFunctions`, on which the proofs rest.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SOA.Stream

/-! ### One mediating event -/

section Event

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {s A B : Set Ω}

/-- The covariance of `X` and `Y` within the strata of the event `s`, averaged. -/
noncomputable def withinCov (μ : Measure Ω) (s : Set Ω) (X Y : Ω → ℝ) : ℝ :=
  μ.real s * cov[X, Y; μ[|s]] + (1 - μ.real s) * cov[X, Y; μ[|sᶜ]]

/-- The covariance of `X` and `Y` carried by the event `s`:
`cov[1_s, X] * cov[1_s, Y] / Var[1_s]`. -/
noncomputable def betweenCov (μ : Measure Ω) (s : Set Ω) (X Y : Ω → ℝ) : ℝ :=
  cov[s.indicator 1, X; μ] * cov[s.indicator 1, Y; μ] / (μ.real s * (1 - μ.real s))

variable [IsProbabilityMeasure μ]

/-- **The law of total covariance for an event.** -/
theorem covariance_eq_withinCov_add_betweenCov (hs : MeasurableSet s) (h0 : μ.real s ≠ 0)
    (h1 : μ.real s ≠ 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    cov[X, Y; μ] = withinCov μ s X Y + betweenCov μ s X Y :=
  covariance_eq_within_add_between hs h0 h1 hX hY hXY

omit [IsProbabilityMeasure μ] in
/-- The path term has the product of the signs of the two links. -/
theorem sign_betweenCov (h0 : 0 < μ.real s) (h1 : μ.real s < 1) :
    SignType.sign (betweenCov μ s X Y) =
      SignType.sign cov[s.indicator 1, X; μ] * SignType.sign cov[s.indicator 1, Y; μ] := by
  have hpos : 0 < (μ.real s * (1 - μ.real s))⁻¹ := inv_pos.2 (mul_pos h0 (sub_pos.2 h1))
  rw [betweenCov, div_eq_mul_inv, sign_mul, sign_mul, sign_pos hpos, mul_one]

/-- **The sign rule for a single path.** If `X` and `Y` are uncorrelated within the strata of
`s`, the sign of their covariance is the product of the signs of their covariances with `s`. -/
theorem sign_covariance_of_withinCov_eq_zero (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) (hw : withinCov μ s X Y = 0) :
    SignType.sign cov[X, Y; μ] =
      SignType.sign cov[s.indicator 1, X; μ] * SignType.sign cov[s.indicator 1, Y; μ] := by
  rw [covariance_eq_withinCov_add_betweenCov hs h0.ne' h1.ne hX hY hXY, hw, zero_add,
    sign_betweenCov h0 h1]

/-- The exact value on a single path: `cov[X, Y] = cov[1_s, X] cov[1_s, Y] / Var[1_s]`. -/
theorem covariance_of_withinCov_eq_zero (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) (hw : withinCov μ s X Y = 0) :
    cov[X, Y; μ] =
      cov[s.indicator 1, X; μ] * cov[s.indicator 1, Y; μ] / (μ.real s * (1 - μ.real s)) := by
  rw [covariance_eq_withinCov_add_betweenCov hs h0.ne' h1.ne hX hY hXY, hw, zero_add, betweenCov]

private theorem sign_add_of_abs_lt {w b : ℝ} (h : |w| < |b|) :
    SignType.sign (w + b) = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [abs_of_neg hb] at h
    rw [sign_neg hb, sign_neg (by linarith [(abs_lt.1 h).2])]
  · exact absurd (h.trans_le (by simp [hb])) (not_lt.2 (abs_nonneg w))
  · rw [abs_of_pos hb] at h
    rw [sign_pos hb, sign_pos (by linarith [(abs_lt.1 h).1])]

/-- **The sign rule when the path is the main effect.** If the within-strata covariance is
smaller in absolute value than the path term, the sign of the covariance is the product of the
signs of the two links. -/
theorem sign_covariance_of_abs_withinCov_lt (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ)
    (hw : |withinCov μ s X Y| < |betweenCov μ s X Y|) :
    SignType.sign cov[X, Y; μ] =
      SignType.sign cov[s.indicator 1, X; μ] * SignType.sign cov[s.indicator 1, Y; μ] := by
  rw [covariance_eq_withinCov_add_betweenCov hs h0.ne' h1.ne hX hY hXY, sign_add_of_abs_lt hw,
    sign_betweenCov h0 h1]

/-- Two effects of the same sign add up (Wellman's `+ ⊕ + = +`). -/
theorem covariance_nonneg_of_withinCov_nonneg (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) (hw : 0 ≤ withinCov μ s X Y)
    (hb : 0 ≤ cov[s.indicator 1, X; μ] * cov[s.indicator 1, Y; μ]) : 0 ≤ cov[X, Y; μ] := by
  rw [covariance_eq_withinCov_add_betweenCov hs h0.ne' h1.ne hX hY hXY]
  exact add_nonneg hw (div_nonneg hb (mul_pos h0 (sub_pos.2 h1)).le)

/-- **The dominance condition is needed.** If the within-strata covariance outweighs a positive
path term, the covariance is negative. -/
theorem covariance_neg_of_betweenCov_lt (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ)
    (hw : betweenCov μ s X Y < -withinCov μ s X Y) : cov[X, Y; μ] < 0 := by
  rw [covariance_eq_withinCov_add_betweenCov hs h0.ne' h1.ne hX hY hXY]
  linarith

/-- The covariance of two events. -/
theorem covariance_indicator_indicator (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator 1, B.indicator 1; μ] = μ.real (A ∩ B) - μ.real A * μ.real B := by
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  rw [covariance_indicator_one_left hA hi, integral_indicator_one hB, integral_indicator_one hB,
    measureReal_restrict_apply hB, Set.inter_comm]

/-- Conditionally independent events are uncorrelated within the strata. -/
theorem withinCov_indicator_eq_zero (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hi : (μ[|s]).real (A ∩ B) = (μ[|s]).real A * (μ[|s]).real B)
    (hi' : (μ[|sᶜ]).real (A ∩ B) = (μ[|sᶜ]).real A * (μ[|sᶜ]).real B) :
    withinCov μ s (A.indicator 1) (B.indicator 1) = 0 := by
  have hs0 : μ s ≠ 0 := fun h => h0.ne' (by simp [Measure.real, h])
  have hc0 : μ sᶜ ≠ 0 := fun h => by
    have : μ.real sᶜ = 0 := by simp [Measure.real, h]
    rw [probReal_compl_eq_one_sub hs] at this
    linarith
  have := cond_isProbabilityMeasure hs0
  have := cond_isProbabilityMeasure hc0
  rw [withinCov, covariance_indicator_indicator hA hB, covariance_indicator_indicator hA hB, hi,
    hi']
  ring

/-- **The sign rule for a chain of three events** `A — s — B` (Wellman's binary case): if `A`
and `B` are conditionally independent given `s` and given `sᶜ`, the sign of their covariance is
the product of the signs of the two links. -/
theorem sign_covariance_indicator_of_condIndep (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hi : (μ[|s]).real (A ∩ B) = (μ[|s]).real A * (μ[|s]).real B)
    (hi' : (μ[|sᶜ]).real (A ∩ B) = (μ[|sᶜ]).real A * (μ[|sᶜ]).real B) :
    SignType.sign cov[A.indicator 1, B.indicator 1; μ] =
      SignType.sign cov[s.indicator 1, A.indicator 1; μ] *
        SignType.sign cov[s.indicator 1, B.indicator 1; μ] := by
  have iA : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have iB : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have iAB : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω) μ := by
    have e : (fun ω => A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω) =
        (A ∩ B).indicator 1 := by
      funext ω
      by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
    rw [e]
    exact (integrable_const (1 : ℝ)).indicator (hA.inter hB)
  exact sign_covariance_of_withinCov_eq_zero hs h0 h1 iA iB iAB
    (withinCov_indicator_eq_zero hs h0 h1 hA hB hi hi')

/-- The exact covariance along a chain of three events:
`cov[1_A, 1_B] = cov[1_s, 1_A] cov[1_s, 1_B] / (P(s) (1 - P(s)))`. -/
theorem covariance_indicator_chain (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hi : (μ[|s]).real (A ∩ B) = (μ[|s]).real A * (μ[|s]).real B)
    (hi' : (μ[|sᶜ]).real (A ∩ B) = (μ[|sᶜ]).real A * (μ[|sᶜ]).real B) :
    cov[A.indicator 1, B.indicator 1; μ] =
      cov[s.indicator 1, A.indicator 1; μ] * cov[s.indicator 1, B.indicator 1; μ] /
        (μ.real s * (1 - μ.real s)) := by
  have iA : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  have iB : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hB
  have iAB : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω) μ := by
    have e : (fun ω => A.indicator (1 : Ω → ℝ) ω * B.indicator (1 : Ω → ℝ) ω) =
        (A ∩ B).indicator 1 := by
      funext ω
      by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
    rw [e]
    exact (integrable_const (1 : ℝ)).indicator (hA.inter hB)
  exact covariance_of_withinCov_eq_zero hs h0 h1 iA iB iAB
    (withinCov_indicator_eq_zero hs h0 h1 hA hB hi hi')

end Event

/-! ### Two paths of opposite sign: the reversal -/

namespace Reversal

/-- Two fair independent coins: `ω.1` is the mediator, `ω.2` a second cause. -/
abbrev Ω : Type := Bool × Bool

local instance : MeasurableSpace Ω := ⊤

/-- The mediating event. -/
def s : Set Ω := {ω | ω.1 = true}

/-- `X` rises with the mediator and with the second cause. -/
def X (ω : Ω) : ℝ := (if ω.1 then 1 else 0) + 2 * (if ω.2 then 1 else 0)

/-- `Y` rises with the mediator and falls with the second cause. -/
def Y (ω : Ω) : ℝ := (if ω.1 then 1 else 0) - 2 * (if ω.2 then 1 else 0)

private theorem cov_unif (f g : Ω → ℝ) :
    cov[f, g; unif Ω] = (∑ ω, f ω * g ω) / 4 - (∑ ω, f ω) / 4 * ((∑ ω, g ω) / 4) := by
  rw [covariance_eq_sub_of_integrable .of_finite .of_finite .of_finite, integral_unif,
    integral_unif, integral_unif]
  simp

/-- **Sign reversal with a second path.** Both links to the mediating event are positive
(`cov[1_s, X] = cov[1_s, Y] = 1/4`), and yet `cov[X, Y] = -3/4`: the second cause, which moves
`X` and `Y` in opposite directions, outweighs the path. -/
theorem reversal :
    cov[s.indicator 1, X; unif Ω] = 1 / 4 ∧ cov[s.indicator 1, Y; unif Ω] = 1 / 4 ∧
      cov[X, Y; unif Ω] = -(3 / 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [cov_unif] <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] <;>
    simp [s, X, Y, Set.indicator] <;> norm_num

/-- In the example the path term is `1/4` and the within-strata covariance is `-1`. -/
theorem betweenCov_eq : betweenCov (unif Ω) s X Y = 1 / 4 := by
  have hs : (unif Ω).real s = 1 / 2 := by
    rw [← integral_indicator_one .of_discrete, integral_unif]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [s, Set.indicator]
    norm_num
  rw [betweenCov, reversal.1, reversal.2.1, hs]
  norm_num

end Reversal

/-! ### First-order stochastic dominance -/

section StochLE

variable {β : Type*} [MeasurableSpace β] [Preorder β] {ν ν' : Measure β} {g : β → ℝ}

/-- **First-order stochastic dominance**: every measurable upper set has at least as much mass
under `ν'` as under `ν`. -/
def StochLE (ν ν' : Measure β) : Prop :=
  ∀ s : Set β, IsUpperSet s → MeasurableSet s → ν s ≤ ν' s

theorem StochLE.lintegral_le (h : StochLE ν ν') (hg : Monotone g) (hgm : Measurable g)
    (h0 : ∀ b, 0 ≤ g b) :
    ∫⁻ b, ENNReal.ofReal (g b) ∂ν ≤ ∫⁻ b, ENNReal.ofReal (g b) ∂ν' := by
  rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ h0) hgm.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν' (ae_of_all _ h0) hgm.aemeasurable]
  exact lintegral_mono fun t =>
    h _ (fun b b' hbb' hb => lt_of_lt_of_le hb (hg hbb')) (measurableSet_lt measurable_const hgm)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

/-- A dominating law gives every bounded increasing function a larger mean. -/
theorem StochLE.integral_le (h : StochLE ν ν') (hg : Monotone g) (hgm : Measurable g) {C : ℝ}
    (hC : ∀ b, |g b| ≤ C) : ∫ b, g b ∂ν ≤ ∫ b, g b ∂ν' := by
  have h0 : ∀ b, 0 ≤ g b + C := fun b => by linarith [neg_abs_le (g b), hC b]
  have hb : ∀ b, ‖g b + C‖ ≤ C + C := fun b => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 b)]
    linarith [le_abs_self (g b), hC b]
  have hm : Measurable fun b => g b + C := hgm.add_const C
  have i : ∀ ρ : Measure β, IsProbabilityMeasure ρ → Integrable (fun b => g b + C) ρ :=
    fun ρ _ => Integrable.of_bound hm.aestronglyMeasurable (C + C) (ae_of_all _ hb)
  have ig : ∀ ρ : Measure β, IsProbabilityMeasure ρ → Integrable g ρ := fun ρ _ =>
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ fun b => by
      rw [Real.norm_eq_abs]; exact hC b)
  have key := h.lintegral_le (g := fun b => g b + C) (fun a b hab => by simpa using hg hab) hm h0
  rw [← ofReal_integral_eq_lintegral_ofReal (i ν ‹_›) (ae_of_all _ h0),
    ← ofReal_integral_eq_lintegral_ofReal (i ν' ‹_›) (ae_of_all _ h0),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0),
    integral_add (ig ν ‹_›) (integrable_const C), integral_add (ig ν' ‹_›) (integrable_const C)]
    at key
  simpa using key

/-- A dominating law gives every bounded decreasing function a smaller mean. -/
theorem StochLE.integral_le_of_antitone (h : StochLE ν ν') (hg : Antitone g)
    (hgm : Measurable g) {C : ℝ} (hC : ∀ b, |g b| ≤ C) : ∫ b, g b ∂ν' ≤ ∫ b, g b ∂ν := by
  have := h.integral_le (g := fun b => -g b) (fun a b hab => neg_le_neg (hg hab)) hgm.neg
    (C := C) fun b => by simpa using hC b
  simp only [integral_neg] at this
  linarith

end StochLE

/-! ### Stochastically monotone kernels: signs multiply along a chain -/

section Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

section Preorder

variable [Preorder α] [Preorder β] [Preorder γ]

/-- A kernel has a **positive influence** (Wellman's `S⁺`): a larger input gives a law that
dominates. -/
def IsStochMonotone (κ : Kernel α β) : Prop := ∀ ⦃a a'⦄, a ≤ a' → StochLE (κ a) (κ a')

/-- A kernel has a **negative influence** (Wellman's `S⁻`): a larger input gives a law that is
dominated. -/
def IsStochAntitone (κ : Kernel α β) : Prop := ∀ ⦃a a'⦄, a ≤ a' → StochLE (κ a') (κ a)

variable {κ : Kernel α β} {η : Kernel β γ} [IsMarkovKernel κ] [IsMarkovKernel η]

omit [Preorder α] [Preorder β] [Preorder γ] [IsMarkovKernel κ] in
theorem comp_real (κ : Kernel α β) (η : Kernel β γ) [IsMarkovKernel η] (a : α) {s : Set γ}
    (hs : MeasurableSet s) : ((η ∘ₖ κ) a).real s = ∫ b, (η b).real s ∂κ a := by
  rw [Measure.real, Kernel.comp_apply' _ _ _ hs,
    ← integral_toReal (η.measurable_coe hs).aemeasurable (ae_of_all _ fun b => measure_lt_top _ _)]
  rfl

omit [Preorder α] [Preorder β] [Preorder γ] in
private theorem stochLE_comp_of {a a' : α} {s : Set γ} (hs : MeasurableSet s)
    (h : ∫ b, (η b).real s ∂κ a ≤ ∫ b, (η b).real s ∂κ a') :
    (η ∘ₖ κ) a s ≤ (η ∘ₖ κ) a' s := by
  rw [← comp_real κ η a hs, ← comp_real κ η a' hs] at h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

omit [Preorder α] [Preorder β] [Preorder γ] [IsMarkovKernel κ] in
private theorem real_bound (η : Kernel β γ) [IsMarkovKernel η] (s : Set γ) (b : β) :
    |(η b).real s| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- **`+ ⊗ + = +`**: a chain of two positive influences is a positive influence. -/
theorem IsStochMonotone.comp (hη : IsStochMonotone η) (hκ : IsStochMonotone κ) :
    IsStochMonotone (η ∘ₖ κ) := fun _ _ haa' s hs hsm =>
  stochLE_comp_of hsm <| (hκ haa').integral_le
    (fun _ _ hbb' => ENNReal.toReal_mono (measure_ne_top _ _) (hη hbb' s hs hsm))
    (η.measurable_coe hsm).ennreal_toReal (real_bound η s)

/-- **`− ⊗ − = +`**: a chain of two negative influences is a positive influence. -/
theorem IsStochAntitone.comp_antitone (hη : IsStochAntitone η) (hκ : IsStochAntitone κ) :
    IsStochMonotone (η ∘ₖ κ) := fun _ _ haa' s hs hsm =>
  stochLE_comp_of hsm <| (hκ haa').integral_le_of_antitone
    (fun _ _ hbb' => ENNReal.toReal_mono (measure_ne_top _ _) (hη hbb' s hs hsm))
    (η.measurable_coe hsm).ennreal_toReal (real_bound η s)

/-- **`+ ⊗ − = −`**: a positive influence after a negative one is a negative influence. -/
theorem IsStochMonotone.comp_antitone (hη : IsStochMonotone η) (hκ : IsStochAntitone κ) :
    IsStochAntitone (η ∘ₖ κ) := fun _ _ haa' s hs hsm =>
  stochLE_comp_of hsm <| (hκ haa').integral_le
    (fun _ _ hbb' => ENNReal.toReal_mono (measure_ne_top _ _) (hη hbb' s hs hsm))
    (η.measurable_coe hsm).ennreal_toReal (real_bound η s)

/-- **`− ⊗ + = −`**: a negative influence after a positive one is a negative influence. -/
theorem IsStochAntitone.comp_monotone (hη : IsStochAntitone η) (hκ : IsStochMonotone κ) :
    IsStochAntitone (η ∘ₖ κ) := fun _ _ haa' s hs hsm =>
  stochLE_comp_of hsm <| (hκ haa').integral_le_of_antitone
    (fun _ _ hbb' => ENNReal.toReal_mono (measure_ne_top _ _) (hη hbb' s hs hsm))
    (η.measurable_coe hsm).ennreal_toReal (real_bound η s)

end Preorder

/-! ### From the sign of a kernel to the sign of a covariance -/

section Cov

variable [LinearOrder α] [Preorder β] {μ : Measure α} [IsProbabilityMeasure μ]
  {κ : Kernel α β} [IsMarkovKernel κ] {f : α → ℝ} {g : β → ℝ} {Cf Cg : ℝ}

omit [LinearOrder α] [Preorder β] in
/-- The covariance of a function of the input and a function of the output of a kernel is the
covariance of the first with the regression of the second on the input. -/
theorem covariance_compProd (hfm : Measurable f) (hf : ∀ a, |f a| ≤ Cf) (hgm : Measurable g)
    (hg : ∀ b, |g b| ≤ Cg) :
    cov[fun z : α × β => f z.1, fun z => g z.2; μ ⊗ₘ κ] =
      cov[f, fun a => ∫ b, g b ∂κ a; μ] := by
  have hG : ∀ a, ‖∫ b, g b ∂κ a‖ ≤ Cg := fun a => by
    refine (norm_integral_le_of_norm_le_const (μ := κ a) (C := Cg)
      (ae_of_all _ fun b => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact hg b
  have hGm : Measurable fun a => ∫ b, g b ∂κ a :=
    (hgm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have i1 : Integrable (fun z : α × β => f z.1) (μ ⊗ₘ κ) :=
    Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable Cf
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hf z.1)
  have i2 : Integrable (fun z : α × β => g z.2) (μ ⊗ₘ κ) :=
    Integrable.of_bound (hgm.comp measurable_snd).aestronglyMeasurable Cg
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hg z.2)
  have i12 : Integrable (fun z : α × β => f z.1 * g z.2) (μ ⊗ₘ κ) :=
    Integrable.of_bound ((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable
      (|Cf| * |Cg|) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hf z.1).trans (le_abs_self _)) ((hg z.2).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
  have j1 : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable Cf
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hf a)
  have j2 : Integrable (fun a => ∫ b, g b ∂κ a) μ :=
    Integrable.of_bound hGm.aestronglyMeasurable Cg (ae_of_all _ hG)
  have j12 : Integrable (fun a => f a * ∫ b, g b ∂κ a) μ :=
    Integrable.of_bound (hfm.mul hGm).aestronglyMeasurable (|Cf| * |Cg|) (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hf a).trans (le_abs_self _)) ((hG a).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _))
  rw [covariance_eq_sub_of_integrable i1 i2 i12, covariance_eq_sub_of_integrable j1 j2 j12,
    Measure.integral_compProd i1, Measure.integral_compProd i2, Measure.integral_compProd i12]
  simp [integral_const_mul]

/-- **A positive influence gives a nonnegative covariance**: if `B` is drawn from a
stochastically monotone kernel at `A`, increasing functions of `A` and of `B` are nonnegatively
correlated, whatever the law of `A`. -/
theorem covariance_compProd_nonneg (hκ : IsStochMonotone κ) (hf : Monotone f)
    (hfm : Measurable f) (hfb : ∀ a, |f a| ≤ Cf) (hg : Monotone g) (hgm : Measurable g)
    (hgb : ∀ b, |g b| ≤ Cg) : 0 ≤ cov[fun z : α × β => f z.1, fun z => g z.2; μ ⊗ₘ κ] := by
  have hG : Monotone fun a => ∫ b, g b ∂κ a := fun a a' haa' =>
    (hκ haa').integral_le hg hgm hgb
  have hGb : ∀ a, ‖∫ b, g b ∂κ a‖ ≤ Cg := fun a => by
    refine (norm_integral_le_of_norm_le_const (μ := κ a) (C := Cg)
      (ae_of_all _ fun b => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact hgb b
  have hGm : Measurable fun a => ∫ b, g b ∂κ a :=
    (hgm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  rw [covariance_compProd hfm hfb hgm hgb]
  refine covariance_nonneg_of_monovary
    (fun i j hij => hf (le_of_lt (lt_of_not_ge fun hji => (hG hji).not_gt hij)))
    (Integrable.of_bound hfm.aestronglyMeasurable Cf
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hfb a))
    (Integrable.of_bound hGm.aestronglyMeasurable Cg (ae_of_all _ hGb))
    (Integrable.of_bound (hfm.mul hGm).aestronglyMeasurable (|Cf| * |Cg|) (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hfb a).trans (le_abs_self _)) ((hGb a).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)))

/-- **A negative influence gives a nonpositive covariance.** -/
theorem covariance_compProd_nonpos (hκ : IsStochAntitone κ) (hf : Monotone f)
    (hfm : Measurable f) (hfb : ∀ a, |f a| ≤ Cf) (hg : Monotone g) (hgm : Measurable g)
    (hgb : ∀ b, |g b| ≤ Cg) : cov[fun z : α × β => f z.1, fun z => g z.2; μ ⊗ₘ κ] ≤ 0 := by
  have hG : Antitone fun a => ∫ b, g b ∂κ a := fun a a' haa' =>
    (hκ haa').integral_le hg hgm hgb
  have hGb : ∀ a, ‖∫ b, g b ∂κ a‖ ≤ Cg := fun a => by
    refine (norm_integral_le_of_norm_le_const (μ := κ a) (C := Cg)
      (ae_of_all _ fun b => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact hgb b
  have hGm : Measurable fun a => ∫ b, g b ∂κ a :=
    (hgm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  rw [covariance_compProd hfm hfb hgm hgb]
  refine covariance_nonpos_of_antivary
    (fun i j hij => hf (le_of_lt (lt_of_not_ge fun hji => (hG hji).not_gt hij)))
    (Integrable.of_bound hfm.aestronglyMeasurable Cf
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hfb a))
    (Integrable.of_bound hGm.aestronglyMeasurable Cg (ae_of_all _ hGb))
    (Integrable.of_bound (hfm.mul hGm).aestronglyMeasurable (|Cf| * |Cg|) (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hfb a).trans (le_abs_self _)) ((hGb a).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)))

end Cov

end Kernel

/-! ### Positive association: FKG and Harris -/

section FKG

variable {L : Type*} [DistribLattice L] [Fintype L]

/-- **The FKG inequality** for monotone functions of any sign: under log-supermodular weights,
two increasing functions are nonnegatively correlated. -/
theorem fkg_real {μ f g : L → ℝ} (hμ₀ : 0 ≤ μ) (hf : Monotone f) (hg : Monotone g)
    (hμ : ∀ a b, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b)) :
    (∑ a, μ a * f a) * ∑ a, μ a * g a ≤ (∑ a, μ a) * ∑ a, μ a * (f a * g a) := by
  set cf : ℝ := ∑ a, |f a|
  set cg : ℝ := ∑ a, |g a|
  have hcf : ∀ a, 0 ≤ f a + cf := fun a => by
    have : |f a| ≤ cf := Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (mem_univ a)
    linarith [neg_abs_le (f a)]
  have hcg : ∀ a, 0 ≤ g a + cg := fun a => by
    have : |g a| ≤ cg := Finset.single_le_sum (fun i _ => abs_nonneg (g i)) (mem_univ a)
    linarith [neg_abs_le (g a)]
  have key := fkg (μ := μ) (f := fun a => f a + cf) (g := fun a => g a + cg) hμ₀ hcf hcg
    (fun a b hab => by simpa using hf hab) (fun a b hab => by simpa using hg hab) hμ
  have e1 : ∑ a, μ a * (f a + cf) = ∑ a, μ a * f a + cf * ∑ a, μ a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, μ a * (g a + cg) = ∑ a, μ a * g a + cg * ∑ a, μ a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e3 : ∑ a, μ a * ((f a + cf) * (g a + cg)) =
      ∑ a, μ a * (f a * g a) + cg * ∑ a, μ a * f a + cf * ∑ a, μ a * g a +
        cf * cg * ∑ a, μ a := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, e2, e3] at key
  nlinarith [key]

end FKG

section Harris

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype β]

/-- The weight of a configuration of independent factors. -/
def prodWeight (p : ι → β → ℝ) (x : ι → β) : ℝ := ∏ i, p i (x i)

omit [DecidableEq ι] [Fintype β] in
/-- Product weights are log-modular. -/
theorem prodWeight_inf_mul_sup (p : ι → β → ℝ) (a b : ι → β) :
    prodWeight p (a ⊓ b) * prodWeight p (a ⊔ b) = prodWeight p a * prodWeight p b := by
  simp only [prodWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases le_total (a i) (b i) with h | h
  · simp [h]
  · simp [h, mul_comm]

/-- **Harris's inequality.** Under independent linearly ordered factors, two increasing
functions are nonnegatively correlated. -/
theorem harris {p : ι → β → ℝ} (hp : ∀ i b, 0 ≤ p i b) {f g : (ι → β) → ℝ} (hf : Monotone f)
    (hg : Monotone g) :
    (∑ x, prodWeight p x * f x) * ∑ x, prodWeight p x * g x ≤
      (∑ x, prodWeight p x) * ∑ x, prodWeight p x * (f x * g x) :=
  fkg_real (fun x => Finset.prod_nonneg fun i _ => hp i (x i)) hf hg fun a b =>
    (prodWeight_inf_mul_sup p a b).ge

/-- Harris's inequality for an increasing and a decreasing function: they are nonpositively
correlated. -/
theorem harris_antitone {p : ι → β → ℝ} (hp : ∀ i b, 0 ≤ p i b) {f g : (ι → β) → ℝ}
    (hf : Monotone f) (hg : Antitone g) :
    (∑ x, prodWeight p x) * ∑ x, prodWeight p x * (f x * g x) ≤
      (∑ x, prodWeight p x * f x) * ∑ x, prodWeight p x * g x := by
  have h := harris hp hf (g := fun x => -g x) fun a b hab => neg_le_neg (hg hab)
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  linarith

omit [LinearOrder β] in
theorem sum_prodWeight {p : ι → β → ℝ} (hp1 : ∀ i, ∑ b, p i b = 1) :
    ∑ x, prodWeight p x = 1 := by
  simp only [prodWeight]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [hp1]

/-- **Harris's inequality for expectations**: `E[f] E[g] ≤ E[f g]` for increasing `f`, `g` of
independent factors with laws `p i`. -/
theorem harris_expectation {p : ι → β → ℝ} (hp : ∀ i b, 0 ≤ p i b) (hp1 : ∀ i, ∑ b, p i b = 1)
    {f g : (ι → β) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ x, prodWeight p x * f x) * ∑ x, prodWeight p x * g x ≤
      ∑ x, prodWeight p x * (f x * g x) := by
  have h := harris hp hf hg
  rwa [sum_prodWeight hp1, one_mul] at h

end Harris

/-- **Positive association needs the lattice condition.** With all the weight on "exactly one of
the two traits", the two traits (each an increasing function) are negatively correlated:
`E[f] E[g] = 1/4 > 0 = E[f g]`. -/
theorem not_fkg_of_exactlyOne :
    ∃ μ f g : Bool × Bool → ℝ, 0 ≤ μ ∧ ∑ a, μ a = 1 ∧ Monotone f ∧ Monotone g ∧
      ∑ a, μ a * (f a * g a) < (∑ a, μ a * f a) * ∑ a, μ a * g a := by
  refine ⟨fun a => if a.1 = a.2 then 0 else 1 / 2, fun a => if a.1 then 1 else 0,
    fun a => if a.2 then 1 else 0, fun a => by positivity, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.sum_prod_type]
    norm_num
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨h, -⟩
    cases a <;> cases b <;> first
      | exact absurd (show (true : Bool) ≤ false from h) (by decide)
      | simp
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨-, h⟩
    cases a' <;> cases b' <;> first
      | exact absurd (show (true : Bool) ≤ false from h) (by decide)
      | simp
  · simp [Fintype.sum_prod_type]

end SOA.Stream
