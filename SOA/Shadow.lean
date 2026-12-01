import SOA.General

/-!
# The anthropic shadow and quantum immortality are one choice: renormalising the death mass

An observer's stream ends when she dies, so the semimeasure over her stream loses mass. SOA
conditions without renormalising, `P(h' | h) = M(h h') / M(h)` (`SOA.Solomonoff.cond`). This file
asks what changes if the lost mass is renormalised away instead, in a finite catastrophe model
(`Model`): world parameter `θ` with prior `π`, per-epoch risk `risk θ` (the stream ends), and,
for a survivor, an observation with law `obs θ`. The *survival-only* model is the case where
`obs θ` does not depend on `θ`.

There are two different ways to renormalise, and they behave differently:

* **per-world** (`normMass`, `normPost`, `normCond`): normalise each world's stream, then mix;
* **global** (`globalCond`): Solomonoff's normalisation `normalize` of the mixture `M` itself,
  `P(xa) = P(x) · M(xa) / Σ_b M(xb)`.

## Main results

SOA (unnormalised):
* `sum_mass_append_singleton`: one epoch after `h` the semimeasure has lost exactly
  `Σ_θ π(θ) · risk θ · ν_θ(h)`, the mass of the streams that end.
* `survNext_eq`, `survNext_lt_one`: the probability of surviving the next epoch is the posterior
  mean of `surv θ`, and is `< 1` whenever every world with prior weight has positive risk.
  **No quantum immortality.**
* `tendsto_survPost_zero`, `monotone_survPost`: survival drives the posterior on any riskier world
  to `0`, and the posterior on the safest world rises at every survival. **No shadow.**
* `tendsto_survExp`: the survival forecast tends to the best survival probability the prior
  allows (`1` only if a risk-free world has prior weight: ordinary learning, not immortality).

Per-world normalisation:
* `normalize_stream`: normalising a world's stream removes exactly the factor `surv θ ^ |h|`.
* `normPost_eq_prior`: in the survival-only model the posterior is the prior after every history.
  **Exact shadow.** `sum_normCond`: the next-symbol probabilities sum to `1`. **Immortality.**

The bridge:
* `post_eq_reweight`: SOA's posterior is the per-world-normalised posterior reweighted by the
  survival likelihood `surv θ ^ |h|` and renormalised. The two differ by the death mass alone.
* `survPost_eq_prior_iff`: SOA itself has an exact shadow iff all worlds with prior weight share
  one positive survival probability (survival is uninformative).
* `survExp_eq_one_iff`: SOA itself has immortality iff every world with prior weight is risk-free
  (no death mass). `survPost_eq_prior_of_survExp_eq_one`: immortality implies the shadow, and
  `Examples.constRisk_shadow_not_immortal` refutes the converse.

Global (Solomonoff) normalisation:
* `globalCond_eq`, `globalCond_eq_sum`: Solomonoff's normalised prediction is SOA's prediction
  conditioned on surviving the next epoch. It mixes the worlds with SOA's posterior *updated on
  survival*. `sum_globalCond`: immortality. `Examples.signal_three_predictions` gives a model where
  SOA, the global normalisation and the per-world normalisation predict `7/16`, `7/12` and `1/2`.
  **Global normalisation gives immortality without the shadow.**

Many observers (`Population`), with `SOA.General`'s bridges, after a catastrophe that leaves
survivors `S w`:
* `postDep_survived`: under any bridge the posterior is the prior reweighted by the bridge weight
  on continuing streams, `Σ_{o ∈ S w} sel w o`.
* `postDep_censusBridge_survivors`: a census over the *survivors* gives the prior back (when no
  world is wiped out). It hands out weight `1` per world among continuing streams, which is
  per-world normalisation. **Shadow.**
* `postDep_censusBridge_population`, `postDep_addressBridge`: a census over the pre-catastrophe
  population reweights by the surviving fraction, and a fixed-address bridge by the number of
  survivors. **No shadow.** `halfKilled_posteriors` gives `1/2` against `1/3` and `1/3`.

## What this says about the conjecture

"Shadow ⟺ no update on survival ⟺ normalisation ⟺ immortality" is only partly true here.
Shadow ⟺ no update on survival holds by definition. Per-world normalisation gives both the
shadow and immortality. But inside SOA the shadow does not imply immortality
(`constRisk_shadow_not_immortal`), and Solomonoff's global normalisation gives immortality
without the shadow. The shadow belongs to renormalising *each world* (or to a census over
survivors). Immortality belongs to renormalising at all.

## Relation to Müller's subjective immortality

Müller (*Law without law*, Quantum 4, 301 (2020), arXiv:1712.01826) takes the first-person
chances to be `P(a | x)` where `P` is the Solomonoff normalisation of a universal mixture `M`
(his §3, the definition of `P` before Postulates 3.2 and the sentence after them). His Postulates
3.2(ii) say that an observer in state `x` always moves to some state `xa`. That is `globalCond`
here, so his Observation 5.4 (Bob, whose external-world semimeasure stops at the meteorite,
always experiences a next state) is `sum_globalCond`. His account of *why* fits
`globalCond_eq_sum`: the weight of the semimeasure that kills Bob is multiplied by its survival
mass, so if that mass is small "other semimeasures will determine Bob1st's states". That is the
posterior updating on survival, so under his postulates there is immortality but no anthropic
shadow. Müller himself says this conclusion is likely an artefact of Postulates 3.2, which
exclude memory loss, and expects quantum-suicide arguments not to work in his theory. SOA's
unnormalised `cond` has neither immortality nor the shadow.

## References

* Ćirković, Sandberg and Bostrom (2010): the conceptual source of the anthropic-shadow claim.
* M. P. Müller, *Law without law: from observer states to physics via algorithmic information
  theory*, Quantum 4, 301 (2020): Postulates 3.2, Solomonoff normalisation (§3), Observation 5.4.
-/

open Finset Filter Topology

namespace SOA.Shadow

/-! ## Solomonoff normalisation of a semimeasure -/

section Normalize

variable {α : Type*} [Fintype α]

/-- Solomonoff's normalisation of a semimeasure `ν` on finite strings: at every step the
continuation probabilities are renormalised over the symbols that continue the stream, so the
mass that a semimeasure loses when its output stops is spread back over the continuations. -/
noncomputable def normalize (ν : List α → ℝ) : List α → ℝ
  | [] => 1
  | a :: h => ν [a] / (∑ b, ν [b]) * normalize (fun t => ν (a :: t)) h

@[simp] theorem normalize_nil (ν : List α → ℝ) : normalize ν [] = 1 := rfl

theorem normalize_append_singleton (ν : List α → ℝ) (h : List α) (a : α) :
    normalize ν (h ++ [a]) = normalize ν h * (ν (h ++ [a]) / ∑ b, ν (h ++ [b])) := by
  induction h generalizing ν with
  | nil => simp [normalize]
  | cons c h ih =>
    simp only [List.cons_append, normalize, ih]
    ring

/-- The normalised semimeasure loses no mass. -/
theorem sum_normalize_append_singleton (ν : List α → ℝ) (h : List α)
    (hν : ∑ b, ν (h ++ [b]) ≠ 0) :
    ∑ a, normalize ν (h ++ [a]) = normalize ν h := by
  simp_rw [normalize_append_singleton, ← Finset.mul_sum, ← Finset.sum_div, div_self hν, mul_one]

end Normalize

/-! ## The catastrophe model -/

/-- A catastrophe model. The world parameter `θ : Θ` has prior `prior`. In each epoch an observer
in world `θ` dies with probability `risk θ` (her stream ends); otherwise she survives and
observes `a : α` with probability `obs θ a`. The survival-only model of the anthropic-shadow
argument is the case where `obs θ` does not depend on `θ` (for instance `α = Unit`). -/
structure Model (Θ α : Type*) [Fintype Θ] [Fintype α] where
  /-- Prior weight of world `θ`. -/
  prior : Θ → ℝ
  /-- Prior weights are nonnegative. -/
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ θ, prior θ = 1
  /-- Probability of catastrophe (death of the observer) per epoch in world `θ`. -/
  risk : Θ → ℝ
  /-- Risks are nonnegative. -/
  risk_nonneg : ∀ θ, 0 ≤ risk θ
  /-- Risks are at most one. -/
  risk_le_one : ∀ θ, risk θ ≤ 1
  /-- Law of the observation made by a survivor in world `θ`. -/
  obs : Θ → α → ℝ
  /-- Observation probabilities are nonnegative. -/
  obs_nonneg : ∀ θ a, 0 ≤ obs θ a
  /-- Each observation law is a probability distribution. -/
  sum_obs : ∀ θ, ∑ a, obs θ a = 1

namespace Model

variable {Θ α : Type*} [Fintype Θ] [Fintype α] (m : Model Θ α)

/-- Survival probability per epoch. -/
def surv (θ : Θ) : ℝ := 1 - m.risk θ

theorem surv_nonneg (θ : Θ) : 0 ≤ m.surv θ := sub_nonneg.2 (m.risk_le_one θ)

theorem surv_le_one (θ : Θ) : m.surv θ ≤ 1 := sub_le_self _ (m.risk_nonneg θ)

/-- Likelihood of the observations `h` in world `θ`, given survival. -/
def lik (θ : Θ) (h : List α) : ℝ := (h.map (m.obs θ)).prod

/-- World `θ`'s stream semimeasure: the probability that the observer survives `|h|` epochs and
observes `h`. -/
def stream (θ : Θ) (h : List α) : ℝ := m.surv θ ^ h.length * m.lik θ h

/-- SOA's semimeasure over the observer's stream: the prior mixture of the worlds' streams. -/
def mass (h : List α) : ℝ := ∑ θ, m.prior θ * m.stream θ h

/-- SOA's (unnormalised) posterior `P(θ | h) = π(θ) ν_θ(h) / M(h)`. -/
noncomputable def post (h : List α) (θ : Θ) : ℝ := m.prior θ * m.stream θ h / m.mass h

/-- SOA's predictive probability `M(h ++ h') / M(h)`. -/
noncomputable def cond (h h' : List α) : ℝ := m.mass (h ++ h') / m.mass h

/-- SOA's probability of surviving the next epoch after `h`. -/
noncomputable def survNext (h : List α) : ℝ := ∑ a, m.cond h [a]

/-- Per-world normalised mixture: normalise each world's stream, then mix by the prior. -/
noncomputable def normMass (h : List α) : ℝ := ∑ θ, m.prior θ * normalize (m.stream θ) h

/-- Posterior on `θ` under the per-world normalised mixture. -/
noncomputable def normPost (h : List α) (θ : Θ) : ℝ :=
  m.prior θ * normalize (m.stream θ) h / m.normMass h

/-- Predictive probability under the per-world normalised mixture. -/
noncomputable def normCond (h h' : List α) : ℝ := m.normMass (h ++ h') / m.normMass h

/-- Predictive probability under Solomonoff's normalisation of the mixture `M` itself. -/
noncomputable def globalCond (h h' : List α) : ℝ :=
  normalize m.mass (h ++ h') / normalize m.mass h

/-! ### Basic algebra -/

theorem prior_ne_zero_exists : ∃ θ, m.prior θ ≠ 0 := by
  by_contra hc
  push Not at hc
  have := m.sum_prior
  simp [hc] at this

theorem lik_nil (θ : Θ) : m.lik θ [] = 1 := rfl

theorem lik_append_singleton (θ : Θ) (h : List α) (a : α) :
    m.lik θ (h ++ [a]) = m.lik θ h * m.obs θ a := by
  simp [lik]

theorem lik_nonneg (θ : Θ) (h : List α) : 0 ≤ m.lik θ h :=
  List.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact m.obs_nonneg θ a

theorem stream_nonneg (θ : Θ) (h : List α) : 0 ≤ m.stream θ h :=
  mul_nonneg (pow_nonneg (m.surv_nonneg θ) _) (m.lik_nonneg θ h)

theorem stream_append_singleton (θ : Θ) (h : List α) (a : α) :
    m.stream θ (h ++ [a]) = m.stream θ h * (m.surv θ * m.obs θ a) := by
  simp only [stream, lik_append_singleton, List.length_append, List.length_singleton, pow_succ]
  ring

theorem sum_stream_append_singleton (θ : Θ) (h : List α) :
    ∑ a, m.stream θ (h ++ [a]) = m.surv θ * m.stream θ h := by
  simp_rw [stream_append_singleton, ← Finset.mul_sum, m.sum_obs, mul_one]
  ring

theorem mass_nonneg (h : List α) : 0 ≤ m.mass h :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (m.prior_nonneg θ) (m.stream_nonneg θ h)

theorem post_nonneg (h : List α) (θ : Θ) : 0 ≤ m.post h θ :=
  div_nonneg (mul_nonneg (m.prior_nonneg θ) (m.stream_nonneg θ h)) (m.mass_nonneg h)

theorem sum_post (h : List α) (hm : m.mass h ≠ 0) : ∑ θ, m.post h θ = 1 := by
  simp_rw [post, ← Finset.sum_div]
  exact div_self hm

/-- **The death mass.** One epoch after `h`, SOA's semimeasure has lost exactly the mass of the
streams that end in that epoch: `Σ_θ π(θ) · risk θ · ν_θ(h)`. -/
theorem sum_mass_append_singleton (h : List α) :
    ∑ a, m.mass (h ++ [a]) = m.mass h - ∑ θ, m.prior θ * m.risk θ * m.stream θ h := by
  simp only [mass]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_stream_append_singleton, surv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  ring

/-! ## SOA: survival is evidence, and there is no immortality -/

/-- SOA's probability of surviving the next epoch is the posterior expectation of the survival
probability. -/
theorem survNext_eq (h : List α) : m.survNext h = ∑ θ, m.post h θ * m.surv θ := by
  simp only [survNext, cond, ← Finset.sum_div, mass]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_stream_append_singleton, post, div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun θ _ => ?_
  ring

/-- **No quantum immortality under SOA.** If every world the prior allows carries a positive
catastrophe risk, then after any history the probability of surviving the next epoch is `< 1`. -/
theorem survNext_lt_one (hrisk : ∀ θ, m.prior θ ≠ 0 → 0 < m.risk θ) (h : List α) :
    m.survNext h < 1 := by
  rw [survNext_eq]
  by_cases hm : m.mass h = 0
  · simp [post, hm]
  obtain ⟨θ₀, -, hθ₀⟩ : ∃ θ ∈ (Finset.univ : Finset Θ), m.post h θ ≠ 0 := by
    by_contra hc
    push Not at hc
    have := m.sum_post h hm
    simp [Finset.sum_eq_zero fun θ hθ => hc θ hθ] at this
  calc ∑ θ, m.post h θ * m.surv θ < ∑ θ, m.post h θ := by
        refine Finset.sum_lt_sum (fun θ _ => mul_le_of_le_one_right (m.post_nonneg h θ)
          (m.surv_le_one θ)) ⟨θ₀, Finset.mem_univ _, ?_⟩
        have hp : m.prior θ₀ ≠ 0 := fun h0 => hθ₀ (by simp [post, h0])
        have : m.surv θ₀ < 1 := by have := hrisk θ₀ hp; simp only [surv]; linarith
        exact mul_lt_of_lt_one_right (lt_of_le_of_ne (m.post_nonneg h θ₀) (Ne.symm hθ₀)) this
    _ = 1 := m.sum_post h hm

/-! ## Per-world normalisation: the exact shadow and immortality -/

/-- Normalising world `θ`'s stream removes the survival factor and leaves the observation
likelihood (for a world that is not certain death). -/
theorem normalize_stream (θ : Θ) (hs : m.risk θ < 1) (h : List α) :
    normalize (m.stream θ) h = m.lik θ h := by
  have hs0 : m.surv θ ≠ 0 := by simp only [surv]; linarith
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h a ih =>
    rw [normalize_append_singleton, ih, sum_stream_append_singleton, stream_append_singleton,
      lik_append_singleton]
    by_cases h0 : m.stream θ h = 0
    · have : m.lik θ h = 0 := by
        simpa [stream, pow_ne_zero _ hs0] using h0
      simp [this]
    · field_simp

theorem normMass_eq (hs : ∀ θ, m.risk θ < 1) (h : List α) :
    m.normMass h = ∑ θ, m.prior θ * m.lik θ h := by
  simp only [normMass, m.normalize_stream _ (hs _)]

theorem normPost_eq (hs : ∀ θ, m.risk θ < 1) (h : List α) (θ : Θ) :
    m.normPost h θ = m.prior θ * m.lik θ h / ∑ θ', m.prior θ' * m.lik θ' h := by
  rw [normPost, m.normalize_stream _ (hs _), m.normMass_eq hs]

/-- **Immortality under per-world normalisation**: the probability of surviving the next epoch
(of making *some* next observation) is `1`. -/
theorem sum_normCond (hs : ∀ θ, m.risk θ < 1) (h : List α) (hm : m.normMass h ≠ 0) :
    ∑ a, m.normCond h [a] = 1 := by
  simp only [normCond, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hm]
  simp_rw [m.normMass_eq hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp_rw [lik_append_singleton, ← mul_assoc, ← Finset.mul_sum, m.sum_obs, mul_one]

/-- Under per-world normalisation the prediction is the ordinary Bayesian one, made with the
survival-blind posterior `normPost`. -/
theorem normCond_eq_sum (hs : ∀ θ, m.risk θ < 1) (h : List α) (a : α) :
    m.normCond h [a] = ∑ θ, m.normPost h θ * m.obs θ a := by
  simp only [normCond, m.normPost_eq hs, m.normMass_eq hs, lik_append_singleton,
    div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- **The exact anthropic shadow under per-world normalisation.** In the survival-only model
(observations carry no information about `θ`), the normalised posterior is the prior after every
history of survivals. -/
theorem normPost_eq_prior (hs : ∀ θ, m.risk θ < 1) {q : α → ℝ} (hq : ∀ θ, m.obs θ = q)
    (h : List α) (hh : (h.map q).prod ≠ 0) (θ : Θ) :
    m.normPost h θ = m.prior θ := by
  simp only [m.normPost_eq hs, lik, hq, ← Finset.sum_mul, m.sum_prior, one_mul]
  exact mul_div_cancel_right₀ _ hh

/-! ## The bridge: SOA = normalised posterior reweighted by the survival likelihood -/

/-- **SOA's posterior is the survival-blind (normalised) posterior reweighted by the survival
likelihood `surv θ ^ |h|`.** The two posteriors differ exactly by the mass that the
normalisation spreads back over continuing streams. -/
theorem post_eq_reweight (hs : ∀ θ, m.risk θ < 1) (h : List α) (θ : Θ) :
    m.post h θ = m.normPost h θ * m.surv θ ^ h.length /
      ∑ θ', m.normPost h θ' * m.surv θ' ^ h.length := by
  simp only [m.normPost_eq hs, div_mul_eq_mul_div, ← Finset.sum_div]
  set Z := ∑ θ', m.prior θ' * m.lik θ' h
  by_cases hZ : Z = 0
  · have h0 : ∀ θ', m.prior θ' * m.lik θ' h = 0 := fun θ' =>
      (Finset.sum_eq_zero_iff_of_nonneg fun θ _ =>
        mul_nonneg (m.prior_nonneg θ) (m.lik_nonneg θ h)).1 hZ θ' (Finset.mem_univ _)
    simp only [post, stream, hZ, div_zero]
    rw [mul_left_comm, h0, mul_zero, zero_div]
  · rw [div_div_div_cancel_right₀ hZ, post, mass]
    simp only [stream]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun θ' _ => by ring

/-! ## Solomonoff's normalisation of the mixture: immortality without the shadow -/

theorem mass_append_singleton_le (h : List α) (a : α) : m.mass (h ++ [a]) ≤ m.mass h := by
  have hle : m.mass (h ++ [a]) ≤ ∑ b, m.mass (h ++ [b]) :=
    Finset.single_le_sum (fun b _ => m.mass_nonneg _) (Finset.mem_univ a)
  have hd : 0 ≤ ∑ θ, m.prior θ * m.risk θ * m.stream θ h := Finset.sum_nonneg fun θ _ =>
    mul_nonneg (mul_nonneg (m.prior_nonneg θ) (m.risk_nonneg θ)) (m.stream_nonneg θ h)
  rw [sum_mass_append_singleton] at hle
  linarith

theorem normalize_mass_ne_zero (h : List α) (hm : m.mass h ≠ 0) : normalize m.mass h ≠ 0 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h a ih =>
    have hpos : 0 < m.mass (h ++ [a]) := lt_of_le_of_ne (m.mass_nonneg _) (Ne.symm hm)
    have hprev : m.mass h ≠ 0 := (lt_of_lt_of_le hpos (m.mass_append_singleton_le h a)).ne'
    have hsum : 0 < ∑ b, m.mass (h ++ [b]) := lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun b _ => m.mass_nonneg _) (Finset.mem_univ a))
    rw [normalize_append_singleton]
    exact mul_ne_zero (ih hprev) (div_pos hpos hsum).ne'

/-- SOA's one-step prediction mixes the worlds by posterior times survival probability. -/
theorem cond_eq_sum (h : List α) (a : α) :
    m.cond h [a] = ∑ θ, m.post h θ * m.surv θ * m.obs θ a := by
  simp only [cond, mass, stream_append_singleton, post, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- **Solomonoff's normalisation of the mixture is SOA conditioned on surviving the next
epoch.** -/
theorem globalCond_eq (h : List α) (hm : m.mass h ≠ 0) (a : α) :
    m.globalCond h [a] = m.cond h [a] / m.survNext h := by
  rw [globalCond, normalize_append_singleton,
    mul_div_cancel_left₀ _ (m.normalize_mass_ne_zero h hm), survNext]
  simp only [cond, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hm]

/-- So the globally normalised prediction mixes the worlds with SOA's posterior *updated on
survival of the next epoch*: survival stays evidence about `θ`. -/
theorem globalCond_eq_sum (h : List α) (hm : m.mass h ≠ 0) (a : α) :
    m.globalCond h [a] = ∑ θ, m.post h θ * m.surv θ / m.survNext h * m.obs θ a := by
  rw [m.globalCond_eq h hm, cond_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- **Immortality under Solomonoff's normalisation.** -/
theorem sum_globalCond (h : List α) (hm : m.mass h ≠ 0) (hs : m.survNext h ≠ 0) :
    ∑ a, m.globalCond h [a] = 1 := by
  simp_rw [m.globalCond_eq h hm, ← Finset.sum_div]
  exact div_self hs

/-! ## The survival-only model: concentration, and the two equivalences -/

/-- Posterior on `θ` after `n` survivals in the survival-only model. -/
noncomputable def survPost (n : ℕ) (θ : Θ) : ℝ :=
  m.prior θ * m.surv θ ^ n / ∑ θ', m.prior θ' * m.surv θ' ^ n

/-- Probability of surviving the next epoch after `n` survivals in the survival-only model. -/
noncomputable def survExp (n : ℕ) : ℝ := ∑ θ, m.survPost n θ * m.surv θ

theorem post_eq_survPost {q : α → ℝ} (hq : ∀ θ, m.obs θ = q) (h : List α)
    (hh : (h.map q).prod ≠ 0) (θ : Θ) :
    m.post h θ = m.survPost h.length θ := by
  simp only [post, mass, stream, lik, hq, survPost, ← mul_assoc, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ hh

theorem survNext_eq_survExp {q : α → ℝ} (hq : ∀ θ, m.obs θ = q) (h : List α)
    (hh : (h.map q).prod ≠ 0) :
    m.survNext h = m.survExp h.length := by
  simp only [survNext_eq, survExp, m.post_eq_survPost hq h hh]

theorem survPost_nonneg (n : ℕ) (θ : Θ) : 0 ≤ m.survPost n θ :=
  div_nonneg (mul_nonneg (m.prior_nonneg θ) (pow_nonneg (m.surv_nonneg θ) n))
    (Finset.sum_nonneg fun θ' _ =>
      mul_nonneg (m.prior_nonneg θ') (pow_nonneg (m.surv_nonneg θ') n))

theorem sum_survPost_pos {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1) (n : ℕ) :
    0 < ∑ θ, m.prior θ * m.surv θ ^ n := by
  have hs0 : 0 < m.surv θ₀ := by simp only [surv]; linarith
  exact lt_of_lt_of_le
    (mul_pos (lt_of_le_of_ne (m.prior_nonneg θ₀) (Ne.symm hp)) (pow_pos hs0 n))
    (Finset.single_le_sum (f := fun θ => m.prior θ * m.surv θ ^ n)
      (fun θ _ => mul_nonneg (m.prior_nonneg θ) (pow_nonneg (m.surv_nonneg θ) n))
      (Finset.mem_univ θ₀))

theorem sum_survPost {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1) (n : ℕ) :
    ∑ θ, m.survPost n θ = 1 := by
  simp only [survPost, ← Finset.sum_div]
  exact div_self (m.sum_survPost_pos hp hs n).ne'

/-- **Survival is evidence against risk.** A world with prior weight and lower risk than `θ`
drives the posterior on `θ` to zero. -/
theorem tendsto_survPost_zero {θ θ' : Θ} (hp : m.prior θ' ≠ 0) (hlt : m.risk θ' < m.risk θ) :
    Tendsto (m.survPost · θ) atTop (𝓝 0) := by
  have hs' : 0 < m.surv θ' := by
    have := m.risk_le_one θ; simp only [surv]; linarith
  have hp' : 0 < m.prior θ' := lt_of_le_of_ne (m.prior_nonneg θ') (Ne.symm hp)
  have hr : m.surv θ / m.surv θ' < 1 := by
    rw [div_lt_one hs']; simp only [surv]; linarith
  have hlim : Tendsto (fun n : ℕ => m.prior θ / m.prior θ' * (m.surv θ / m.surv θ') ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (m.surv_nonneg θ) hs'.le) hr).const_mul (m.prior θ / m.prior θ')
  refine squeeze_zero (m.survPost_nonneg · θ) (fun n => ?_) hlim
  rw [survPost, div_pow, div_mul_div_comm]
  have hden : m.prior θ' * m.surv θ' ^ n ≤ ∑ θ'', m.prior θ'' * m.surv θ'' ^ n :=
    Finset.single_le_sum (f := fun θ => m.prior θ * m.surv θ ^ n)
      (fun θ _ => mul_nonneg (m.prior_nonneg θ) (pow_nonneg (m.surv_nonneg θ) n))
      (Finset.mem_univ θ')
  exact div_le_div_of_nonneg_left
    (mul_nonneg (m.prior_nonneg θ) (pow_nonneg (m.surv_nonneg θ) n))
    (mul_pos hp' (pow_pos hs' n)) hden

/-- **The posterior on the safest world rises with every survival.** -/
theorem monotone_survPost {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1)
    (hmin : ∀ θ, m.risk θ₀ ≤ m.risk θ) :
    Monotone (m.survPost · θ₀) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hA := m.sum_survPost_pos hp hs n
  have hA' := m.sum_survPost_pos hp hs (n + 1)
  have hstep : ∑ θ, m.prior θ * m.surv θ ^ (n + 1) ≤
      m.surv θ₀ * ∑ θ, m.prior θ * m.surv θ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ => ?_
    have : m.surv θ ≤ m.surv θ₀ := by simp only [surv]; linarith [hmin θ]
    rw [pow_succ]
    nlinarith [mul_nonneg (m.prior_nonneg θ) (pow_nonneg (m.surv_nonneg θ) n)]
  simp only [survPost]
  rw [div_le_div_iff₀ hA hA', pow_succ]
  have h0 : 0 ≤ m.prior θ₀ * m.surv θ₀ ^ n :=
    mul_nonneg (m.prior_nonneg θ₀) (pow_nonneg (m.surv_nonneg θ₀) n)
  nlinarith

/-- **SOA's survival forecast tends to the best survival probability the prior allows.** If
`θ₀` has prior weight and the lowest risk among the worlds with prior weight, the probability of
surviving the next epoch tends to `surv θ₀`; it stays below `1` unless that world is risk-free. -/
theorem tendsto_survExp {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1)
    (hmin : ∀ θ, m.prior θ ≠ 0 → m.risk θ₀ ≤ m.risk θ) :
    Tendsto m.survExp atTop (𝓝 (m.surv θ₀)) := by
  have heq : ∀ n, m.survExp n =
      m.surv θ₀ - ∑ θ, m.survPost n θ * (m.surv θ₀ - m.surv θ) := by
    intro n
    simp only [survExp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      m.sum_survPost hp hs n]
    ring
  have hterm : ∀ θ, Tendsto (fun n => m.survPost n θ * (m.surv θ₀ - m.surv θ)) atTop (𝓝 0) := by
    intro θ
    by_cases hθ : m.prior θ = 0
    · simp [survPost, hθ]
    rcases (hmin θ hθ).lt_or_eq with hlt | heq'
    · simpa using (m.tendsto_survPost_zero hp hlt).mul_const (m.surv θ₀ - m.surv θ)
    · simp [surv, heq']
  have := (tendsto_finsetSum Finset.univ fun θ _ => hterm θ).const_sub (m.surv θ₀)
  simp only [Finset.sum_const_zero, sub_zero] at this
  exact this.congr fun n => (heq n).symm

/-- **When SOA has an exact shadow.** Survival leaves SOA's posterior at the prior for every
number of survivals iff all worlds with prior weight share one positive survival probability:
survival is uninformative. -/
theorem survPost_eq_prior_iff :
    (∀ n, m.survPost n = m.prior) ↔ ∃ c, 0 < c ∧ ∀ θ, m.prior θ ≠ 0 → m.surv θ = c := by
  constructor
  · intro H
    have key : ∀ θ, m.prior θ * m.surv θ / ∑ θ', m.prior θ' * m.surv θ' = m.prior θ :=
      fun θ => by simpa only [survPost, pow_one] using congrFun (H 1) θ
    have hA : ∑ θ', m.prior θ' * m.surv θ' ≠ 0 := by
      intro hA
      obtain ⟨θ, hθ⟩ := m.prior_ne_zero_exists
      exact hθ (by rw [← key θ, hA, div_zero])
    refine ⟨_, lt_of_le_of_ne (Finset.sum_nonneg fun θ _ =>
      mul_nonneg (m.prior_nonneg θ) (m.surv_nonneg θ)) (Ne.symm hA), fun θ hθ => ?_⟩
    have := key θ
    rw [div_eq_iff hA] at this
    exact mul_left_cancel₀ hθ this
  · rintro ⟨c, hc, hsc⟩ n
    funext θ
    have hsum : ∑ θ', m.prior θ' * m.surv θ' ^ n = c ^ n := by
      have : ∀ θ', m.prior θ' * m.surv θ' ^ n = m.prior θ' * c ^ n := fun θ' => by
        by_cases h0 : m.prior θ' = 0
        · simp [h0]
        · rw [hsc θ' h0]
      simp only [this, ← Finset.sum_mul, m.sum_prior, one_mul]
    rw [survPost, hsum]
    by_cases h0 : m.prior θ = 0
    · simp [h0]
    · rw [hsc θ h0, mul_div_cancel_right₀ _ (pow_ne_zero n hc.ne')]

/-- **When SOA has quantum immortality.** SOA predicts certain survival after every number of
survivals iff every world with prior weight is risk-free, i.e. iff the semimeasure loses no
mass. -/
theorem survExp_eq_one_iff :
    (∀ n, m.survExp n = 1) ↔ ∀ θ, m.prior θ ≠ 0 → m.risk θ = 0 := by
  constructor
  · intro H θ hθ
    have h0 := H 0
    simp only [survExp, survPost, pow_zero, mul_one, m.sum_prior, div_one]
      at h0
    have hz : ∑ θ, m.prior θ * m.risk θ = 0 := by
      have : ∑ θ, m.prior θ * m.risk θ = ∑ θ, m.prior θ - ∑ θ, m.prior θ * m.surv θ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun θ _ => by simp only [surv]; ring
      rw [this, m.sum_prior, h0, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun θ _ =>
      mul_nonneg (m.prior_nonneg θ) (m.risk_nonneg θ)).1 hz θ (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_left hθ
  · intro H n
    obtain ⟨θ₀, hθ₀⟩ := m.prior_ne_zero_exists
    have hs : m.risk θ₀ < 1 := by rw [H θ₀ hθ₀]; exact one_pos
    rw [survExp, ← m.sum_survPost hθ₀ hs n]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h0 : m.prior θ = 0
    · simp [survPost, h0]
    · simp [surv, H θ h0]

/-- Immortality implies the shadow, in SOA. -/
theorem survPost_eq_prior_of_survExp_eq_one (H : ∀ n, m.survExp n = 1) (n : ℕ) :
    m.survPost n = m.prior :=
  m.survPost_eq_prior_iff.2 ⟨1, one_pos, fun θ hθ => by
    simp [surv, m.survExp_eq_one_iff.1 H θ hθ]⟩ n

end Model

/-! ## Instances and negative tests -/

namespace Examples

/-- Two worlds with prior `1/2` each, risk `1/2` (`true`) and `1/4` (`false`), and no
observations beyond survival. -/
noncomputable def twoRisks : Model Bool Unit where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun θ => if θ then 1 / 2 else 1 / 4
  risk_nonneg := fun θ => by cases θ <;> norm_num
  risk_le_one := fun θ => by cases θ <;> norm_num
  obs := fun _ _ => 1
  obs_nonneg := fun _ _ => zero_le_one
  sum_obs := fun _ => by simp

theorem twoRisks_risk_pos : ∀ θ, twoRisks.prior θ ≠ 0 → 0 < twoRisks.risk θ := by
  intro θ _; cases θ <;> norm_num [twoRisks]

/-- `survNext_lt_one` applies: after any history SOA gives survival probability `< 1`. -/
example (h : List Unit) : twoRisks.survNext h < 1 :=
  twoRisks.survNext_lt_one twoRisks_risk_pos h

/-- The riskier world's posterior goes to `0`. -/
example : Tendsto (twoRisks.survPost · true) atTop (𝓝 0) :=
  twoRisks.tendsto_survPost_zero (θ' := false) (by norm_num [twoRisks])
    (by norm_num [twoRisks])

/-- SOA's survival forecast tends to `3/4`, the safer world's survival probability. -/
example : Tendsto twoRisks.survExp atTop (𝓝 (3 / 4)) := by
  have := twoRisks.tendsto_survExp (θ₀ := false) (by norm_num [twoRisks])
    (by norm_num [twoRisks]) (fun θ _ => by cases θ <;> norm_num [twoRisks])
  have hs : twoRisks.surv false = 3 / 4 := by norm_num [Model.surv, twoRisks]
  rwa [hs] at this

/-- **Negative test for the shadow under SOA.** After one survival SOA's posterior on the riskier
world is `2/5`, not the prior `1/2`, while the per-world normalised posterior stays `1/2`. -/
theorem twoRisks_post_ne_normPost :
    twoRisks.post [()] true = 2 / 5 ∧ twoRisks.normPost [()] true = 1 / 2 := by
  constructor
  · norm_num [Model.post, Model.mass, Model.stream, Model.lik, Model.surv, twoRisks]
  · rw [twoRisks.normPost_eq_prior (fun θ => by cases θ <;> norm_num [twoRisks])
      (q := fun _ => 1) (fun _ => rfl) [()] (by simp)]
    norm_num [twoRisks]

/-- Constant risk `1/2`: shadow without immortality. -/
noncomputable def constRisk : Model Bool Unit where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun _ => 1 / 2
  risk_nonneg := fun _ => by norm_num
  risk_le_one := fun _ => by norm_num
  obs := fun _ _ => 1
  obs_nonneg := fun _ _ => zero_le_one
  sum_obs := fun _ => by simp

/-- **Shadow does not imply immortality.** With equal risks SOA's posterior never moves, yet
SOA's survival forecast is `1/2`. So "shadow ⟺ immortality" fails inside SOA. -/
theorem constRisk_shadow_not_immortal :
    (∀ n, constRisk.survPost n = constRisk.prior) ∧ ¬ ∀ n, constRisk.survExp n = 1 := by
  refine ⟨constRisk.survPost_eq_prior_iff.2 ⟨1 / 2, by norm_num, fun θ _ => ?_⟩, fun H => ?_⟩
  · norm_num [Model.surv, constRisk]
  · have := constRisk.survExp_eq_one_iff.1 H true (by norm_num [constRisk])
    norm_num [constRisk] at this

/-- Two worlds whose survivors see a signal: the risky world (`true`, risk `1/2`) shows `true`
with probability `1/4`, the safe world (`false`, risk `0`) with probability `3/4`. -/
noncomputable def signal : Model Bool Bool where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun θ => if θ then 1 / 2 else 0
  risk_nonneg := fun θ => by cases θ <;> norm_num
  risk_le_one := fun θ => by cases θ <;> norm_num
  obs := fun θ a => if θ then (if a then 1 / 4 else 3 / 4) else (if a then 3 / 4 else 1 / 4)
  obs_nonneg := fun θ a => by cases θ <;> cases a <;> norm_num
  sum_obs := fun θ => by cases θ <;> norm_num

/-- **Solomonoff's normalisation gives immortality but no shadow.** Before any observation,
SOA predicts the signal `true` with probability `7/16` (and death with `1/4`); Solomonoff's
normalised mixture predicts it with `7/12`, i.e. SOA conditioned on survival; the per-world
normalised mixture predicts `1/2`, the prior average. Both normalisations sum to `1` over the
next symbol, but only the per-world one ignores survival. -/
theorem signal_three_predictions :
    signal.cond [] [true] = 7 / 16 ∧ signal.survNext [] = 3 / 4 ∧
      signal.globalCond [] [true] = 7 / 12 ∧ signal.normCond [] [true] = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Model.cond, Model.mass, Model.stream, Model.lik, Model.surv, signal]
  · norm_num [Model.survNext, Model.cond, Model.mass, Model.stream, Model.lik, Model.surv, signal]
  · norm_num [Model.globalCond, normalize, Model.mass, Model.stream, Model.lik, Model.surv,
      signal]
  · norm_num [Model.normCond, Model.normMass, normalize, Model.stream, Model.lik, Model.surv,
      signal]

example : ∑ a, signal.globalCond [] [a] = 1 :=
  signal.sum_globalCond [] (by norm_num [Model.mass, Model.stream, Model.lik, signal])
    (by rw [signal_three_predictions.2.1]; norm_num)

example : ∑ a, signal.normCond [] [a] = 1 :=
  signal.sum_normCond (fun θ => by cases θ <;> norm_num [signal]) []
    (by norm_num [Model.normMass, signal])

end Examples

/-! ## Many observers: which bridges show a shadow -/

namespace Population

open MeasureTheory SOA.General
open scoped ENNReal

variable {W O : Type*} [MeasurableSpace W] [Fintype O] [DecidableEq O]

/-- The history "I survived the catastrophe" as a world-dependent life kernel: in world `w` the
survivors `S w` have it, everyone else's stream has ended. -/
noncomputable def survived (S : W → Finset O) : W → O → Unit → ℝ≥0∞ :=
  fun w o _ => if o ∈ S w then 1 else 0

/-- The prior `μ` reweighted by `f`: `P(E) = ∫_E f dμ / ∫ f dμ`. -/
noncomputable def reweight (μ : Measure W) (f : W → ℝ≥0∞) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, f w ∂μ) / ∫⁻ w, f w ∂μ

/-- After surviving, the posterior under any bridge is the prior reweighted by the bridge's
weight on the streams that continue: `Σ_{o ∈ S w} sel w o`, the population analogue of the
survival probability `surv θ`. -/
theorem postDep_survived (μ : Measure W) (b : Bridge W O) (S : W → Finset O) (E : Set W) :
    postDep μ b (survived S) () E = reweight μ (fun w => ∑ o ∈ S w, b.sel w o) E := by
  have : ∀ w, ∑ o, b.sel w o * survived S w o () = ∑ o ∈ S w, b.sel w o := fun w => by
    simp only [survived, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [postDep, jointDep, this, reweight, Measure.restrict_univ]

/-- **Census over the survivors: the exact shadow.** The census bridge whose reference class is
the observers alive after the catastrophe gives total weight `1` to the continuing streams of
every world with a survivor, which is per-world normalisation. If the catastrophe never kills
everyone, the posterior after surviving is the prior. -/
theorem postDep_censusBridge_survivors (μ : Measure W) (S : W → Finset O)
    (hne : ∀ w, (S w).Nonempty) (E : Set W) :
    postDep μ (censusBridge S) (survived S) () E = μ E / μ Set.univ := by
  rw [postDep_survived]
  have : ∀ w, ∑ o ∈ S w, (censusBridge S).sel w o = 1 := fun w => by
    rw [← sum_censusBridge_sel S w (hne w), ← Finset.sum_subset (Finset.subset_univ _)]
    intro o _ ho
    simp [censusBridge, ho]
  simp only [reweight, this, lintegral_one, Measure.restrict_apply_univ]

/-- **Census over the pre-catastrophe population: survival is evidence.** The posterior is the
prior reweighted by the surviving fraction `|S w| / |P w|`. -/
theorem postDep_censusBridge_population (μ : Measure W) (P S : W → Finset O)
    (hSP : ∀ w, S w ⊆ P w) (E : Set W) :
    postDep μ (censusBridge P) (survived S) () E =
      reweight μ (fun w => ((S w).card : ℝ≥0∞) / (P w).card) E := by
  rw [postDep_survived]
  congr 1
  funext w
  have : ∀ o ∈ S w, (censusBridge P).sel w o = ((P w).card : ℝ≥0∞)⁻¹ := fun o ho => by
    simp [censusBridge, hSP w ho]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Fixed-address bridge: survival is evidence, weighted by the number of survivors (SIA).** -/
theorem postDep_addressBridge (μ : Measure W) (P S : W → Finset O) (hSP : ∀ w, S w ⊆ P w)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (E : Set W) :
    postDep μ (addressBridge (fun w o => o ∈ P w) c) (survived S) () E =
      reweight μ (fun w => ((S w).card : ℝ≥0∞)) E := by
  rw [postDep_survived]
  have : ∀ w, ∑ o ∈ S w, (addressBridge (fun w o => o ∈ P w) c).sel w o = c * (S w).card :=
    fun w => by
      rw [Finset.sum_congr rfl fun o ho => (by simp [addressBridge, hSP w ho] :
        (addressBridge (fun w o => o ∈ P w) c).sel w o = c), Finset.sum_const, nsmul_eq_mul,
        mul_comm]
  simp only [reweight, this]
  rw [lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hc,
    ENNReal.mul_div_mul_left _ _ hc0 hc]

/-! ### Instance: two equiprobable worlds, two observers, the catastrophe kills one of them in
world `true` -/

/-- Survivors: observer `0` only in world `true`, both in world `false`. -/
def halfKilled : Bool → Finset (Fin 2) := fun w => if w then {0} else Finset.univ

theorem halfKilled_nonempty (w : Bool) : (halfKilled w).Nonempty := by
  cases w <;> simp [halfKilled]

/-- Census over survivors: `P(true | survived) = 1/2`, the prior. Census over the population and
the address bridge: `P(true | survived) = 1/3`. -/
theorem halfKilled_posteriors :
    postDep Measure.count (censusBridge halfKilled) (survived halfKilled) () {true} = 2⁻¹ ∧
      postDep Measure.count (censusBridge fun _ => Finset.univ) (survived halfKilled) ()
        {true} = 3⁻¹ ∧
      postDep Measure.count (addressBridge (fun _ (o : Fin 2) => o ∈ Finset.univ) 1)
        (survived halfKilled) () {true} = 3⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [postDep_censusBridge_survivors _ _ halfKilled_nonempty]
    simp [Measure.count_apply_finite _ (Set.toFinite _)]
  · rw [postDep_censusBridge_population _ _ _ fun _ => Finset.subset_univ _, reweight,
      lintegral_singleton, lintegral_fintype, Fintype.sum_bool]
    simp only [halfKilled, ite_true, Bool.false_eq_true, ite_false, Finset.card_singleton,
      Finset.card_univ, Fintype.card_fin, Measure.count_singleton, mul_one, Nat.cast_one,
      Nat.cast_ofNat]
    rw [← ENNReal.mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
      mul_add, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  · rw [postDep_addressBridge _ _ _ (fun _ => Finset.subset_univ _) one_ne_zero
      ENNReal.one_ne_top, reweight, lintegral_singleton, lintegral_fintype, Fintype.sum_bool]
    simp only [halfKilled, ite_true, Bool.false_eq_true, ite_false, Finset.card_singleton,
      Finset.card_univ, Fintype.card_fin, Measure.count_singleton, mul_one]
    norm_num

end Population

end SOA.Shadow
