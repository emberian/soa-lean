import SOA.Papers.Olum.Population
import SOA.Stream.SizeBiasParadoxes
import SOA.Stream.Association

/-!
# Multiplicity pumping and directional Bayesianism (Mariven, 2026)

Source: an X thread by Mariven (@psychiel), 2026-12-01 (`source/mariven/`). Two claims.

**(A) Multiplicity pumping.** "Am I more likely to have my multiplicity pumped conditional on
being attractive than on being unattractive? -> yes. The difference is likely negligible, but
non-zero [...] So, since my being attractive is overweighted as a possibility even though my
perception of my own attractiveness is fixed by my state, I should expect that I'm more
attractive than I think I am. [...] You can do the same thing for a very large class of
properties -- those that are plausibly associated with multiplicity, even if only weakly. Which
includes thinking a lot about anthropics."

**(B) Directional Bayesianism.** "all else held equal (i.e. once we control for confounders
[...]), we can immediately estimate that people with tattoos are more likely to have a higher
pain tolerance than people without, since there'll be some non-zero correlation between pain
tolerance and aversion to tattoos, and this seems to be the main first-order effect relating
the two."

## What is proved

Everything is an instance of size-biased sampling (`SOA.Stream.SizeBias`). For an experiment
`E`, an evidential state `a` and a world `w`, let `count a w` be the number of observers in `w`
whose evidence is `a` (the copies of me) and `pop w` the number of all observers in `w`.

* `Bridge.posterior_obs_eq_worldPosterior`, `worldPosterior_real_sub`: **every bridge
  size-biases the world prior**, with size "the probability that the bridge shows `a` in `w`";
  so its posterior on any `X` differs from the prior by `cov[1_X, size] / E[size]`.
* `worldPosterior_address`, `worldPosterior_census`: the **address bridge (SIA)** has size
  `count a w`; the **census bridge (SSA)** has size `count a w / pop w`.

(A), under the address bridge, with `e` the event "somebody with my evidence exists":

* `address_shift`: `P_address(X | a) - P(X | e) = cov[1_X, count | e] / E[count | e]`.
* `address_shift_pos_iff`: for `0 < P(X | e) < 1` the shift is positive iff
  `E[count | X, e] > E[count | Xᶜ, e]`. The right side is Mariven's step 1 in expected-copy
  form, the left side the conclusion of step 2, and they are equivalent. (The source's step 1
  says "more likely to have my multiplicity pumped", a probability of duplication; the two forms
  agree when duplication is one event with a fixed number of copies, as in `Example`.)
* `address_odds`: the odds of `X` are multiplied by `E[count | X, e] / E[count | Xᶜ, e]`.
* `abs_address_shift_le`: `|shift| ≤ √Var[count | e] / (2 E[count | e])`: half the coefficient
  of variation of my multiplicity given my evidence. This bounds how large the shift can be; it
  is small ("negligible") only when that coefficient of variation is small.

Where the shift is absent or reversed:

* `census_eq_cond`: under the **census bridge**, if all observers of a world share my evidence
  (the multiplicity is copies of me), the posterior is `P(· | e)` exactly. No shift, however
  strongly the multiplicity is associated with `X`.
* `address_eq_cond_of_count_le_one`, `address_eq_census_of_unit`: with **at most one of me in
  each world** the address bridge also returns `P(· | e)`. Single-observer evidence is plain
  conditioning for both bridges (cf. `Experiment.addressBridge_sel_eq_censusBridge_sel`).
* `address_eq_prior_of_count_eq`: if the multiplicity lives in **other observers** (there is
  the same number of me in every world), the address bridge returns the prior: SIA does not see
  the others.
* `census_real_lt_of_pop`: in that case the census bridge shifts the *other* way: if worlds with
  `X` have more observers, `P_census(X | a) < P(X)`.
* `worldPosterior_mix`: with prior weights `a₀`, `a₁` on the two bridges the posterior is the
  mixture of the two posteriors with weights proportional to `aᵢ P_i(a)`: the current evidence
  `a` moves `a₀ : a₁` by `P_address(a) / P_census(a)`. In the separate multi-step setting of
  `Experiment.posterior_address_div_census`, a history of single-observer existence evidence
  does not move `a₀ : a₁` at all.

"Anthropics-thinkers are overrepresented in the anthropic distribution":

* `toReal_normalizedRule_address`, `toReal_normalizedRule_census`, `address_share_sub`: the
  probability that the addressed observer has property `a` is the size-biased mean of the share
  of `a` in a world, and exceeds the census value by `cov[share a, pop] / E[pop]`. So the claim
  holds iff the share of thinkers is positively correlated with the number of observers.

(B):

* `directional_sign`: the sign rule for one mediating event with nothing else relating the two
  variables; `directional_sign_of_main_effect`: the same when the path term dominates;
  `SOA.Stream.Reversal.reversal`: false otherwise (re-exported from `SOA.Stream.Association`).
* `address_shift_sign_of_path`: (A) and (B) together. If the property `X` and my multiplicity
  are related only through a mediating event `s` ("being selected for duplication"), the sign of
  the anthropic shift is `sign cov[1_s, 1_X] * sign cov[1_s, count]`.

## Fidelity

* **(A) holds under the address bridge, not under the census bridge.** The source does not name
  its anthropic weighting; "overweighted as a possibility" is SIA. Under SSA with a reference
  class made only of my copies the conclusion is false (`census_eq_cond`); under SSA with a wider
  reference class it has the opposite sign for multiplicity that lives in other observers
  (`census_real_lt_of_pop`). A prior mixing the two bridges gets a weighted share of the address
  shift (`worldPosterior_mix`).
* **What the shift is measured against.** The baseline is `P(X | e)`, conditioning on my
  evidence with no anthropic weighting. An agent whose credence already is the address-bridge
  posterior has no further correction to make; "more attractive than I think I am" is true only
  relative to the unweighted baseline.
* **The property is a set of worlds.** `X : Set W`, so all observers with my evidence in a world
  share it. That fits copies of me; a property that differs between observers with the same
  evidence in one world is not modelled here.
* **"My perception [...] is fixed by my state"** is modelled by conditioning on the evidence
  `a`: the baseline is `P(X | e)`, and the multiplicity enters through `count a`, the number of
  observers *in that same evidential state*. Copies of me with different evidence do not count.
* **"non-zero"** is not a theorem: the shift is zero iff `cov[1_X, count | e] = 0`
  (`address_shift_eq_zero_iff`). "Good things tend to be weakly correlated" gives `≥ 0` at best
  (`SOA.Stream.harris`), and only for increasing functions of independent factors; under
  selection it fails (`SOA.Stream.berkson`, `SOA.Stream.not_fkg_of_exactlyOne`).
* **(B)** needs: (i) `X` and `Y` uncorrelated within each stratum of the mediator ("all else
  held equal"), or (ii) that residual covariance smaller than the path term ("the main
  first-order effect"). The source's conclusion is about a correlation, which is symmetric, so
  reading it against the causal arrow is fine (unlike Wellman's FSD influences; see
  `SOA.Stream.Association`).
* **Assumed.** Finitely many worlds and candidate observers (the setting of
  `SOA.Stream.Experiment`). The prior over worlds is arbitrary.
* **Non-vacuity.** `Example.address_real`, `Example.census_real`: a prior in which attractive
  people are duplicated with probability `1/2` and the others with probability `1/4`; the
  address bridge moves `P(attractive)` from `1/2` to `6/11`, the census bridge leaves it at
  `1/2`. The hand-picked numbers are confined to that example.

## References

* Mariven (@psychiel), thread on X, 2026-12-01; archived at
  `source/mariven/2026-12-01-directional-bayesianism.md`: the excerpt pasted by ember (with
  elisions), not the whole thread.
* R. Arratia, L. Goldstein, F. Kochman, *Size bias for one and all*, Probability Surveys 16
  (2019) 1–61, arXiv:1308.2729. Read: §§1–2.
* M. P. Wellman, *Fundamental concepts of qualitative probabilistic networks*, Artificial
  Intelligence 44 (1990) 257–303. Read: §§3–4.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SOA.Stream

namespace Experiment

variable {W O α : Type*} [Fintype W] [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W]

/-! ### The world prior as a measure -/

section Prior

variable (E : Experiment W O α)

omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem prior_ne_top (w : W) : E.prior w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (E.sum_prior ▸ Finset.single_le_sum (fun _ _ => zero_le) (mem_univ w))

/-- The world prior, as a measure. -/
noncomputable def priorMeasure : Measure W := ∑ w, E.prior w • Measure.dirac w

omit [Fintype O] in
@[simp]
theorem priorMeasure_singleton (w : W) : E.priorMeasure {w} = E.prior w := by
  simp only [priorMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton w), smul_eq_mul]
  rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [hw'])
    (fun h => absurd (mem_univ w) h)]
  simp

instance : IsProbabilityMeasure E.priorMeasure :=
  ⟨by simp [priorMeasure, E.sum_prior]⟩

omit [Fintype O] in
theorem lintegral_priorMeasure (f : W → ℝ≥0∞) :
    ∫⁻ w, f w ∂E.priorMeasure = ∑ w, E.prior w * f w := by
  rw [lintegral_fintype]
  simp [mul_comm]

omit [Fintype O] in
theorem integral_priorMeasure (f : W → ℝ) :
    ∫ w, f w ∂E.priorMeasure = ∑ w, (E.prior w).toReal * f w := by
  rw [integral_fintype .of_finite]
  simp [Measure.real]

omit [Fintype O] in
/-- **Olum's `tilt` is the size-biased law.** -/
theorem tilt_eq_sizeBiased (n : W → ℝ≥0) (w : W) :
    tilt E.prior (fun w => n w) w = sizeBiased E.priorMeasure n {w} := by
  have h : ∑ w', E.prior w' * ({w} : Set W).indicator (fun ω => (n ω : ℝ≥0∞)) w' =
      E.prior w * n w := by
    rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [hw'])
      (fun h => absurd (mem_univ w) h)]
    simp
  rw [sizeBiased_apply (measurableSet_singleton w), lintegral_priorMeasure,
    ← lintegral_indicator (measurableSet_singleton w), lintegral_priorMeasure, tilt, h,
    div_eq_mul_inv, mul_comm]

end Prior

/-! ### Every bridge size-biases the world prior -/

section Bridge

variable [DecidableEq α] {E : Experiment W O α}

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Bridge.emitIn_ne_top (b : E.Bridge) (w : W) (a : α) : b.emitIn w a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using b.sum_emitIn_le_one w {a})

/-- The size by which the bridge `b` reweights the world `w` on the evidence `a`: the
probability that the stream it outputs in `w` shows `a`. -/
noncomputable def Bridge.size (b : E.Bridge) (a : α) (w : W) : ℝ≥0 := (b.emitIn w a).toNNReal

/-- The posterior over worlds of the bridge `b` after the evidence `a`. -/
noncomputable def Bridge.worldPosterior (b : E.Bridge) (a : α) : Measure W :=
  sizeBiased E.priorMeasure (b.size a)

/-- **Every bridge size-biases the world prior**: the posterior weight of a world in
`SOA.Stream.posterior` is its mass under the size-biased law. -/
theorem Bridge.posterior_obs_eq_worldPosterior (b : E.Bridge) (w : W) (a : α) :
    posterior E.prior b.obs w [a] = b.worldPosterior a {w} := by
  rw [b.posterior_obs_singleton, Bridge.worldPosterior, ← tilt_eq_sizeBiased]
  simp [Bridge.size, ENNReal.coe_toNNReal (b.emitIn_ne_top _ a)]

/-- **The shift of any bridge**: the posterior probability of `X` exceeds the prior by
`cov[1_X, size] / E[size]`. -/
theorem Bridge.worldPosterior_real_sub (b : E.Bridge) (a : α) (X : Set W)
    (hpos : 0 < ∫ w, (b.size a w : ℝ) ∂E.priorMeasure) :
    (b.worldPosterior a).real X - E.priorMeasure.real X =
      cov[X.indicator 1, fun w => (b.size a w : ℝ); E.priorMeasure] /
        ∫ w, (b.size a w : ℝ) ∂E.priorMeasure :=
  sizeBiased_real_sub_real .of_discrete .of_finite hpos .of_discrete

/-- **A mixture of two bridges** (prior weights `a₀`, `a₁`) gives the mixture of the two world
posteriors, with weights proportional to `aᵢ` times the probability that bridge `i` shows the
evidence. -/
theorem Bridge.worldPosterior_mix (b₀ b₁ : E.Bridge) (a : α) {a₀ a₁ : ℝ≥0} (ha₀ : a₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (h₀ : ∫⁻ w, b₀.size a w ∂E.priorMeasure ≠ 0)
    (h₁ : ∫⁻ w, b₁.size a w ∂E.priorMeasure ≠ 0) :
    sizeBiased E.priorMeasure (fun w => a₀ * b₀.size a w + a₁ * b₁.size a w) =
      ((a₀ * ∫⁻ w, b₀.size a w ∂E.priorMeasure) /
          (a₀ * ∫⁻ w, b₀.size a w ∂E.priorMeasure + a₁ * ∫⁻ w, b₁.size a w ∂E.priorMeasure)) •
          b₀.worldPosterior a +
        ((a₁ * ∫⁻ w, b₁.size a w ∂E.priorMeasure) /
          (a₀ * ∫⁻ w, b₀.size a w ∂E.priorMeasure + a₁ * ∫⁻ w, b₁.size a w ∂E.priorMeasure)) •
          b₁.worldPosterior a :=
  sizeBiased_mix ha₀ ha₁ .of_discrete h₀ (lintegral_size_ne_top .of_finite) h₁
    (lintegral_size_ne_top .of_finite)

/-- The mixture of the previous theorem is the world posterior of the mixture of the two
bridges in `SOA.Stream.posterior` (`Experiment.posterior_obs_mix`). -/
theorem posterior_obs_mix_eq_sizeBiased (b₀ b₁ : E.Bridge) (a₀ a₁ : ℝ≥0) (w : W) (a : α) :
    ∑ i : Bool, posterior (fun iw : Bool × W => (bif iw.1 then (a₁ : ℝ≥0∞) else a₀) * E.prior iw.2)
        (fun iw => (bif iw.1 then b₁ else b₀).obs iw.2) (i, w) [a] =
      sizeBiased E.priorMeasure (fun w => a₀ * b₀.size a w + a₁ * b₁.size a w) {w} := by
  rw [posterior_obs_mix, ← tilt_eq_sizeBiased]
  simp [Bridge.size, ENNReal.coe_toNNReal (Bridge.emitIn_ne_top _ _ a)]

end Bridge

/-! ### Address and census: number and share of the observers with my evidence -/

section Count

variable [DecidableEq α] [DecidableEq O] (E : Experiment W O α)

/-- The number of observers in the world `w` whose evidence is `a`: the copies of me. -/
def count (a : α) (w : W) : ℕ := #{o ∈ E.alive w | E.reveal w o = a}

/-- The number of observers in the world `w`. -/
def pop (w : W) : ℕ := #(E.alive w)

/-- The event "somebody with the evidence `a` exists". -/
def evidence (a : α) : Set W := {w | E.count a w ≠ 0}

omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] [DecidableEq O] in
theorem count_le_pop (a : α) (w : W) : E.count a w ≤ E.pop w :=
  Finset.card_le_card (Finset.filter_subset _ _)

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
private theorem emitIn_aux (a : α) (w : W) (c : ℝ≥0∞) :
    ∑ o, (if E.reveal w o = a then (if o ∈ E.alive w then c else 0) else 0) =
      E.count a w * c := by
  have h : ∀ o, (if E.reveal w o = a then (if o ∈ E.alive w then c else 0) else 0) =
      if o ∈ ({o ∈ E.alive w | E.reveal w o = a} : Finset O) then c else 0 := fun o => by
    by_cases h1 : E.reveal w o = a <;> by_cases h2 : o ∈ E.alive w <;> simp [h1, h2]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, count]

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem emitIn_addressBridge (a : α) (w : W) :
    E.addressBridge.emitIn w a = E.count a w / Fintype.card O := by
  simp only [Bridge.emitIn, addressBridge, emitIn_aux, div_eq_mul_inv]

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem emitIn_censusBridge (a : α) (w : W) :
    E.censusBridge.emitIn w a = E.count a w / E.pop w := by
  simp only [Bridge.emitIn, censusBridge, emitIn_aux, div_eq_mul_inv, pop]

omit [MeasurableSingletonClass W] in
/-- **The address bridge (SIA) size-biases by the number of observers with my evidence.** -/
theorem worldPosterior_address [Nonempty O] (a : α) :
    E.addressBridge.worldPosterior a =
      sizeBiased E.priorMeasure (fun w => (E.count a w : ℝ≥0)) := by
  have h : E.addressBridge.size a =
      fun w => (Fintype.card O : ℝ≥0)⁻¹ * (E.count a w : ℝ≥0) := by
    funext w
    simp [Bridge.size, emitIn_addressBridge, div_eq_inv_mul]
  rw [Bridge.worldPosterior, h, sizeBiased_smul _ _ (by simp)]

omit [MeasurableSingletonClass W] in
/-- **The census bridge (SSA) size-biases by the share of the observers with my evidence.** -/
theorem worldPosterior_census (a : α) :
    E.censusBridge.worldPosterior a =
      sizeBiased E.priorMeasure (fun w => (E.count a w : ℝ≥0) / E.pop w) := by
  have h : E.censusBridge.size a = fun w => (E.count a w : ℝ≥0) / E.pop w := by
    funext w
    simp [Bridge.size, emitIn_censusBridge]
  rw [Bridge.worldPosterior, h]

/-! ### (A) Multiplicity pumping under the address bridge -/

omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] [DecidableEq O] in
theorem indicator_evidence_count (a : α) :
    (E.evidence a).indicator (fun w => (E.count a w : ℝ≥0)) = fun w => (E.count a w : ℝ≥0) := by
  funext w
  by_cases hw : w ∈ E.evidence a
  · simp [hw]
  · have : E.count a w = 0 := by simpa [evidence] using hw
    simp [hw, this]

variable {E} in
omit [Fintype O] [DecidableEq O] in
theorem integral_count_cond_pos {a : α} (he : E.priorMeasure (E.evidence a) ≠ 0) :
    0 < ∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a] := by
  have := cond_isProbabilityMeasure he
  have h1 : ∫ w, (E.evidence a).indicator (1 : W → ℝ) w ∂E.priorMeasure[|E.evidence a] = 1 := by
    rw [integral_indicator_one .of_discrete, cond_real .of_discrete, Set.inter_self,
      inv_mul_cancel₀]
    exact (ENNReal.toReal_pos he (measure_ne_top _ _)).ne'
  have h2 : ∫ w, (E.evidence a).indicator (1 : W → ℝ) w ∂E.priorMeasure[|E.evidence a] ≤
      ∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a] := by
    refine integral_mono .of_finite .of_finite fun w => ?_
    by_cases hw : w ∈ E.evidence a
    · have : 1 ≤ E.count a w := Nat.one_le_iff_ne_zero.2 hw
      simpa [hw] using this
    · simp [hw]
  linarith

variable [Nonempty O]

/-- Under the address bridge, the posterior is the size-biased law of the prior conditioned on
the evidence, with my multiplicity as the size. -/
theorem worldPosterior_address_eq_cond (a : α) (he : E.priorMeasure (E.evidence a) ≠ 0) :
    E.addressBridge.worldPosterior a =
      sizeBiased E.priorMeasure[|E.evidence a] (fun w => (E.count a w : ℝ≥0)) := by
  rw [worldPosterior_address, ← sizeBiased_indicator .of_discrete he (measure_ne_top _ _),
    indicator_evidence_count]

/-- **Multiplicity pumping, exactly.** Under the address bridge, the credence in `X` given my
evidence exceeds the credence given only that somebody with my evidence exists by
`cov[1_X, count | e] / E[count | e]`. -/
theorem address_shift (a : α) (X : Set W) (he : E.priorMeasure (E.evidence a) ≠ 0) :
    (E.addressBridge.worldPosterior a).real X - (E.priorMeasure[|E.evidence a]).real X =
      cov[X.indicator 1, fun w => ((E.count a w : ℝ≥0) : ℝ); E.priorMeasure[|E.evidence a]] /
        ∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a] := by
  have := cond_isProbabilityMeasure he
  rw [worldPosterior_address_eq_cond E a he]
  exact sizeBiased_real_sub_real .of_discrete .of_finite (integral_count_cond_pos he) .of_discrete

/-- The shift is zero iff the property and my multiplicity are uncorrelated given the
evidence. -/
theorem address_shift_eq_zero_iff (a : α) (X : Set W) (he : E.priorMeasure (E.evidence a) ≠ 0) :
    (E.addressBridge.worldPosterior a).real X = (E.priorMeasure[|E.evidence a]).real X ↔
      cov[X.indicator 1, fun w => ((E.count a w : ℝ≥0) : ℝ);
        E.priorMeasure[|E.evidence a]] = 0 := by
  have := cond_isProbabilityMeasure he
  rw [worldPosterior_address_eq_cond E a he]
  exact sizeBiased_real_eq_real_iff .of_discrete .of_finite (integral_count_cond_pos he)
    .of_discrete

/-- **Mariven's step 1 is an iff.** For `0 < P(X | e) < 1`, the address bridge raises the
credence in `X` iff my expected multiplicity is larger given `X` than given not-`X` (both given
the evidence). -/
theorem address_shift_pos_iff (a : α) (X : Set W) (he : E.priorMeasure (E.evidence a) ≠ 0)
    (h0 : 0 < (E.priorMeasure[|E.evidence a]).real X)
    (h1 : (E.priorMeasure[|E.evidence a]).real X < 1) :
    (E.priorMeasure[|E.evidence a]).real X < (E.addressBridge.worldPosterior a).real X ↔
      ∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a][|Xᶜ] <
        ∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a][|X] := by
  have := cond_isProbabilityMeasure he
  rw [worldPosterior_address_eq_cond E a he]
  exact real_lt_sizeBiased_real_iff_cond .of_discrete .of_finite (integral_count_cond_pos he)
    .of_discrete h0 h1

/-- **The odds form.** The address bridge multiplies the odds of `X` given the evidence by the
ratio of my expected multiplicities given `X` and given not-`X`. -/
theorem address_odds (a : α) (X : Set W) (he : E.priorMeasure (E.evidence a) ≠ 0) :
    (E.addressBridge.worldPosterior a).real X / (E.addressBridge.worldPosterior a).real Xᶜ =
      (E.priorMeasure[|E.evidence a]).real X / (E.priorMeasure[|E.evidence a]).real Xᶜ *
        ((∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a][|X]) /
          ∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a][|Xᶜ]) := by
  have := cond_isProbabilityMeasure he
  rw [worldPosterior_address_eq_cond E a he]
  exact sizeBiased_real_div .of_discrete .of_finite (integral_count_cond_pos he) .of_discrete

/-- **"Negligible", quantified.** The shift is at most half the coefficient of variation of my
multiplicity given the evidence. -/
theorem abs_address_shift_le (a : α) (X : Set W) (he : E.priorMeasure (E.evidence a) ≠ 0) :
    |(E.addressBridge.worldPosterior a).real X - (E.priorMeasure[|E.evidence a]).real X| ≤
      √Var[fun w => ((E.count a w : ℝ≥0) : ℝ); E.priorMeasure[|E.evidence a]] /
        (∫ w, ((E.count a w : ℝ≥0) : ℝ) ∂E.priorMeasure[|E.evidence a]) / 2 := by
  have := cond_isProbabilityMeasure he
  rw [worldPosterior_address_eq_cond E a he]
  exact abs_sizeBiased_real_sub_real_le_half .of_discrete (integral_count_cond_pos he)
    .of_discrete .of_discrete

/-- **(A) and (B) together.** If the property `X` and my multiplicity are uncorrelated within
the strata of a mediating event `s` (given the evidence), the sign of the anthropic shift is the
product of the signs of the two links. -/
theorem address_shift_sign_of_path (a : α) (X s : Set W)
    (he : E.priorMeasure (E.evidence a) ≠ 0)
    (h0 : 0 < (E.priorMeasure[|E.evidence a]).real s)
    (h1 : (E.priorMeasure[|E.evidence a]).real s < 1)
    (hw : withinCov E.priorMeasure[|E.evidence a] s (X.indicator 1)
      (fun w => ((E.count a w : ℝ≥0) : ℝ)) = 0) :
    SignType.sign ((E.addressBridge.worldPosterior a).real X -
        (E.priorMeasure[|E.evidence a]).real X) =
      SignType.sign cov[s.indicator 1, X.indicator 1; E.priorMeasure[|E.evidence a]] *
        SignType.sign cov[s.indicator 1, fun w => ((E.count a w : ℝ≥0) : ℝ);
          E.priorMeasure[|E.evidence a]] := by
  have := cond_isProbabilityMeasure he
  rw [address_shift E a X he, div_eq_mul_inv, sign_mul,
    sign_pos (inv_pos.2 (integral_count_cond_pos he)), mul_one]
  exact sign_covariance_of_withinCov_eq_zero .of_discrete h0 h1 .of_finite .of_finite .of_finite
    hw

/-! ### Where the shift is absent -/

omit [Nonempty O] in
/-- **No pumping under the census bridge.** If in every world the observers all share my
evidence or none does, the census bridge returns the prior conditioned on the evidence, however
my multiplicity is distributed. -/
theorem census_eq_cond (a : α) (he : E.priorMeasure (E.evidence a) ≠ 0)
    (hall : ∀ w, E.count a w = E.pop w ∨ E.count a w = 0) :
    E.censusBridge.worldPosterior a = E.priorMeasure[|E.evidence a] := by
  have h : (fun w => (E.count a w : ℝ≥0) / E.pop w) = (E.evidence a).indicator 1 := by
    funext w
    by_cases hw : w ∈ E.evidence a
    · have hc : E.count a w ≠ 0 := hw
      have hp : E.count a w = E.pop w := (hall w).resolve_right hc
      have : (E.pop w : ℝ≥0) ≠ 0 := by rw [← hp]; exact_mod_cast hc
      simp [hw, hp, this]
    · have : E.count a w = 0 := by simpa [evidence] using hw
      simp [hw, this]
  rw [worldPosterior_census, h, sizeBiased_indicator_one .of_discrete he (measure_ne_top _ _)]

/-- **No pumping with at most one of me in each world.** Then the address bridge returns the
prior conditioned on the evidence. -/
theorem address_eq_cond_of_count_le_one (a : α) (he : E.priorMeasure (E.evidence a) ≠ 0)
    (h1 : ∀ w, E.count a w ≤ 1) :
    E.addressBridge.worldPosterior a = E.priorMeasure[|E.evidence a] := by
  have h : (fun w => (E.count a w : ℝ≥0)) = (E.evidence a).indicator 1 := by
    funext w
    by_cases hw : w ∈ E.evidence a
    · have hc : E.count a w ≠ 0 := hw
      have : E.count a w = 1 := le_antisymm (h1 w) (Nat.one_le_iff_ne_zero.2 hc)
      simp [hw, this]
    · have : E.count a w = 0 := by simpa [evidence] using hw
      simp [hw, this]
  rw [worldPosterior_address, h, sizeBiased_indicator_one .of_discrete he (measure_ne_top _ _)]

omit [MeasurableSingletonClass W] in
/-- **The address bridge does not see other observers.** If there is the same positive number of
observers with my evidence in every world, the address bridge returns the prior. -/
theorem address_eq_prior_of_count_eq (a : α) {k : ℕ} (hk : k ≠ 0) (h : ∀ w, E.count a w = k) :
    E.addressBridge.worldPosterior a = E.priorMeasure := by
  rw [worldPosterior_address]
  simp only [h]
  exact sizeBiased_const (by exact_mod_cast hk)

omit [Nonempty O] in
/-- **The census bridge shifts the other way for other observers.** With exactly one observer
with my evidence in every world, if the worlds with `X` have at least `k₁` observers and the
others at most `k₀ < k₁`, the census bridge lowers the credence in `X`. -/
theorem census_real_lt_of_pop (a : α) (X : Set W) (h : ∀ w, E.count a w = 1)
    (h0 : 0 < E.priorMeasure.real X) (h1 : E.priorMeasure.real X < 1) {k₀ k₁ : ℕ} (hk₀ : 0 < k₀)
    (hk : k₀ < k₁) (hin : ∀ w ∈ X, k₁ ≤ E.pop w) (hout : ∀ w ∈ Xᶜ, E.pop w ≤ k₀) :
    (E.censusBridge.worldPosterior a).real X < E.priorMeasure.real X := by
  have hpop : ∀ w, 0 < E.pop w := fun w => by
    have := E.count_le_pop a w
    rw [h w] at this
    exact this
  have hpos : 0 < ∫ w, (((E.count a w : ℝ≥0) / E.pop w : ℝ≥0) : ℝ) ∂E.priorMeasure := by
    rw [integral_priorMeasure]
    have hsum : ∑ w, (E.prior w).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun w _ => E.prior_ne_top w, E.sum_prior, ENNReal.toReal_one]
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
    refine Finset.sum_pos' (fun w _ => by positivity) ⟨w, mem_univ w, ?_⟩
    have : (0 : ℝ) < E.pop w := by exact_mod_cast hpop w
    have hw' : 0 < (E.prior w).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw)
    simp only [h, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_one]
    positivity
  rw [worldPosterior_census]
  refine sizeBiased_real_lt_real_of_bounds (c₀ := (k₀ : ℝ)⁻¹) (c₁ := (k₁ : ℝ)⁻¹) .of_discrete
    .of_finite hpos .of_discrete h0 h1 ?_ ?_ ?_
  · exact inv_strictAnti₀ (by exact_mod_cast hk₀) (by exact_mod_cast hk)
  · intro w hw
    simp only [h, Nat.cast_one, one_div]
    exact inv_anti₀ (by exact_mod_cast hk₀.trans hk) (by exact_mod_cast hin w hw)
  · intro w hw
    simp only [h, Nat.cast_one, one_div]
    exact inv_anti₀ (by exact_mod_cast hpop w) (by exact_mod_cast hout w hw)

end Count

/-- **Single-observer experiments.** With one candidate observer the address and the census
bridge give the same world posterior, the prior conditioned on the evidence. -/
theorem address_eq_census_of_unit [DecidableEq α] (F : Experiment W Unit α) (a : α)
    (he : F.priorMeasure (F.evidence a) ≠ 0) :
    F.addressBridge.worldPosterior a = F.priorMeasure[|F.evidence a] ∧
      F.censusBridge.worldPosterior a = F.priorMeasure[|F.evidence a] := by
  have hpop : ∀ w, F.pop w ≤ 1 := fun w => by
    simpa [pop] using Finset.card_le_univ (F.alive w)
  refine ⟨F.address_eq_cond_of_count_le_one a he fun w => (F.count_le_pop a w).trans (hpop w),
    F.census_eq_cond a he fun w => ?_⟩
  have h1 := F.count_le_pop a w
  have h2 := hpop w
  omega

/-! ### "Overrepresented in the anthropic distribution" -/

section Share

variable [DecidableEq α] [Fintype α] [DecidableEq O] (E : Experiment W O α)

/-- The share of the observers of the world `w` who have the property `a` (`0` in an empty
world). -/
noncomputable def share (a : α) (w : W) : ℝ := E.count a w / E.pop w

omit [DecidableEq α] [Fintype α] [DecidableEq O] in
omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem sum_prior_toReal : ∑ w, (E.prior w).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun w _ => E.prior_ne_top w, E.sum_prior, ENNReal.toReal_one]

omit [DecidableEq α] [Fintype α] [DecidableEq O] in
omit [Fintype O] in
theorem integral_pop : ∫ w, ((E.pop w : ℝ≥0) : ℝ) ∂E.priorMeasure =
    ∑ w, (E.prior w).toReal * E.pop w := by
  rw [integral_priorMeasure]
  simp

omit [Fintype α] in
omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] [DecidableEq O] in
theorem pop_mul_share (a : α) (w : W) : (E.pop w : ℝ) * E.share a w = E.count a w := by
  rw [share]
  by_cases hp : E.pop w = 0
  · have := E.count_le_pop a w
    have hc : E.count a w = 0 := by omega
    simp [hp, hc]
  · field_simp

/-- **Under the address bridge, the probability of being an observer with property `a` is the
size-biased mean of the share of `a`**, with the number of observers as the size. -/
theorem toReal_normalizedRule_address [Nonempty O] (h : List α) (a : α)
    (hpos : 0 < ∫ w, ((E.pop w : ℝ≥0) : ℝ) ∂E.priorMeasure) :
    (E.addressBridge.normalizedRule h a).toReal =
      ∫ w, E.share a w ∂sizeBiased E.priorMeasure (fun w => (E.pop w : ℝ≥0)) := by
  have hO : (Fintype.card O : ℝ) ≠ 0 := by positivity
  have h1 : (E.addressBridge.emit a).toReal =
      (∑ w, (E.prior w).toReal * E.count a w) / Fintype.card O := by
    rw [Bridge.emit_eq_sum_emitIn, ENNReal.toReal_sum fun w _ =>
      ENNReal.mul_ne_top (E.prior_ne_top w) (Bridge.emitIn_ne_top _ w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [emitIn_addressBridge, ENNReal.toReal_mul, ENNReal.toReal_div]
    simp [mul_div_assoc]
  have h2 : (∑ a', E.addressBridge.emit a').toReal =
      (∑ w, (E.prior w).toReal * E.pop w) / Fintype.card O := by
    rw [Bridge.sum_emit, ENNReal.toReal_sum fun w _ => ENNReal.mul_ne_top (E.prior_ne_top w)
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (show E.addressBridge.mass w ≤ 1 from E.addressBridge.sum_le_one w)), Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mass_addressBridge, ENNReal.toReal_mul, ENNReal.toReal_div]
    simp [mul_div_assoc, pop]
  change (E.addressBridge.emit a / ∑ a', E.addressBridge.emit a').toReal = _
  rw [ENNReal.toReal_div, h1, h2, integral_sizeBiased .of_discrete .of_finite hpos,
    integral_pop, integral_priorMeasure]
  rw [integral_pop] at hpos
  have e : ∑ w, (E.prior w).toReal * (((E.pop w : ℝ≥0) : ℝ) * E.share a w) =
      ∑ w, (E.prior w).toReal * E.count a w :=
    Finset.sum_congr rfl fun w _ => by rw [NNReal.coe_natCast, pop_mul_share]
  rw [e]
  field_simp

/-- **Under the census bridge, the probability of being an observer with property `a` is the
prior mean of the share of `a`**, when no world is empty. -/
theorem toReal_normalizedRule_census (h : List α) (a : α) (hne : ∀ w, (E.alive w).Nonempty) :
    (E.censusBridge.normalizedRule h a).toReal = ∫ w, E.share a w ∂E.priorMeasure := by
  have h2 : ∑ a', E.censusBridge.emit a' = 1 := by
    rw [Bridge.sum_emit]
    simp [mass_censusBridge E (hne _), E.sum_prior]
  change (E.censusBridge.emit a / ∑ a', E.censusBridge.emit a').toReal = _
  rw [h2, div_one, Bridge.emit_eq_sum_emitIn, ENNReal.toReal_sum fun w _ =>
    ENNReal.mul_ne_top (E.prior_ne_top w) (Bridge.emitIn_ne_top _ w a), integral_priorMeasure]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [emitIn_censusBridge, ENNReal.toReal_mul, ENNReal.toReal_div]
  simp [share]

omit [Fintype O] [Fintype α] [DecidableEq O] in
/-- **Who is overrepresented in the anthropic distribution.** The address probability of being
an observer with property `a` exceeds the mean share of `a` by `cov[share a, pop] / E[pop]`:
the property is overrepresented iff its share is positively correlated with the number of
observers. -/
theorem address_share_sub (a : α) (hpos : 0 < ∫ w, ((E.pop w : ℝ≥0) : ℝ) ∂E.priorMeasure) :
    ∫ w, E.share a w ∂sizeBiased E.priorMeasure (fun w => (E.pop w : ℝ≥0)) -
        ∫ w, E.share a w ∂E.priorMeasure =
      cov[E.share a, fun w => ((E.pop w : ℝ≥0) : ℝ); E.priorMeasure] /
        ∫ w, ((E.pop w : ℝ≥0) : ℝ) ∂E.priorMeasure :=
  integral_sizeBiased_sub_integral .of_discrete .of_finite hpos .of_finite .of_finite

end Share

end Experiment

/-! ### A labelled example: duplication weakly associated with a property -/

namespace Example

open Experiment

/-- The prior of the example, on worlds `(attractive, duplicated)`: attractive with probability
`1/2`; duplicated with probability `1/2` if attractive and `1/4` if not. -/
noncomputable def q (w : Bool × Bool) : ℝ≥0 := if w.1 then 1 / 4 else if w.2 then 1 / 8 else 3 / 8

/-- **Example.** One observer, or two if duplicated. Introspection shows the same thing in every
world (`reveal` is constant): the evidence is fixed. -/
noncomputable def pumped : Experiment (Bool × Bool) Bool Unit where
  prior w := q w
  sum_prior := by
    have h : ∑ w, q w = 1 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, q]
      norm_num
    exact_mod_cast h
  alive w := if w.2 then univ else {false}
  reveal _ _ := ()

/-- The property: being attractive. -/
def X : Set (Bool × Bool) := {w | w.1 = true}

theorem count_pumped (w : Bool × Bool) : pumped.count () w = if w.2 then 2 else 1 := by
  obtain ⟨a, b⟩ := w
  cases b <;> simp [count, pumped]

theorem pop_pumped (w : Bool × Bool) : pumped.pop w = if w.2 then 2 else 1 := by
  obtain ⟨a, b⟩ := w
  cases b <;> simp [pop, pumped]

theorem prior_toReal (w : Bool × Bool) : (pumped.prior w).toReal = q w := rfl

/-- The prior credence in the property is `1/2`. -/
theorem prior_real : pumped.priorMeasure.real X = 1 / 2 := by
  rw [← integral_indicator_one .of_discrete, integral_priorMeasure]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prior_toReal, q, X, Set.indicator]
  norm_num

/-- The evidence excludes no world. -/
theorem evidence_pumped : pumped.evidence () = Set.univ := by
  ext w
  simp [evidence, count_pumped]
  split_ifs <;> norm_num

/-- **Under the address bridge the credence in the property is `6/11`**, not `1/2`: the shift
`1/22` is `cov[1_X, count] / E[count] = (1/16) / (11/8)`. -/
theorem address_real : (pumped.addressBridge.worldPosterior ()).real X = 6 / 11 := by
  have hpos : 0 < ∫ w, ((pumped.count () w : ℝ≥0) : ℝ) ∂pumped.priorMeasure := by
    rw [integral_priorMeasure]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, prior_toReal, q, count_pumped]
    norm_num
  rw [worldPosterior_address, sizeBiased_real .of_discrete .of_finite hpos .of_discrete,
    ← integral_indicator .of_discrete, integral_priorMeasure, integral_priorMeasure]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prior_toReal, q, count_pumped, X,
    Set.indicator]
  norm_num

/-- **Under the census bridge the credence in the property stays `1/2`.** -/
theorem census_real : (pumped.censusBridge.worldPosterior ()).real X = 1 / 2 := by
  have h : (fun w => (pumped.count () w : ℝ≥0) / pumped.pop w) = fun _ => 1 := by
    funext w
    rw [count_pumped, pop_pumped]
    split_ifs <;> norm_num
  rw [worldPosterior_census, h, sizeBiased_const one_ne_zero, prior_real]

end Example

/-! ### (B) Directional Bayesianism -/

section Directional

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {s : Set Ω}

/-- **Directional Bayesianism, all else equal.** If `X` and `Y` are uncorrelated once the
mediating event `s` is held fixed, the sign of their correlation is the product of the signs of
their correlations with `s`. (Tattoos and pain tolerance, with `s` "averse to tattoos", the
mediator the source names.) -/
theorem directional_sign (hs : MeasurableSet s) (h0 : 0 < μ.real s) (h1 : μ.real s < 1)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ)
    (hw : cov[X, Y; μ[|s]] = 0) (hw' : cov[X, Y; μ[|sᶜ]] = 0) :
    SignType.sign cov[X, Y; μ] =
      SignType.sign cov[s.indicator 1, X; μ] * SignType.sign cov[s.indicator 1, Y; μ] :=
  sign_covariance_of_withinCov_eq_zero hs h0 h1 hX hY hXY (by simp [withinCov, hw, hw'])

/-- **Directional Bayesianism, main first-order effect.** The same sign rule when the
covariance that remains within the strata of `s` is smaller in absolute value than the term
carried by `s`. -/
theorem directional_sign_of_main_effect (hs : MeasurableSet s) (h0 : 0 < μ.real s)
    (h1 : μ.real s < 1) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ)
    (hw : |withinCov μ s X Y| < |betweenCov μ s X Y|) :
    SignType.sign cov[X, Y; μ] =
      SignType.sign cov[s.indicator 1, X; μ] * SignType.sign cov[s.indicator 1, Y; μ] :=
  sign_covariance_of_abs_withinCov_lt hs h0 h1 hX hY hXY hw

end Directional

end SOA.Stream
