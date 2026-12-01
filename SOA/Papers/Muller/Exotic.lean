import SOA.Stream.Experiment
import SOA.Stream.UniversalMixture
import SOA.Solomonoff.LDependence
import SOA.Solomonoff.Coding

/-!
# Müller §6: Boltzmann brains and simulated agents, as stream mixtures

Müller, *Law without law*, §6 applies his postulate (first-person chances are conditional
algorithmic probability) to two "exotic scenarios". Both compare *several program families for
one stream*: a world together with a locator that reads an observer off it, against a program
that outputs the same stream without that world. Here all of them are hypotheses of one
`SOA.Stream.mixture`, and the claims of §6 become statements about the mixture's predictions
`cond (mixture a ν) x t` and posterior weights.

This replaces the description-length section of the toy `SOA/Simulation.lean`, whose
world × bridge × life factorisation could not express a program that outputs the stream without
the host world (`lanes/audit-fable/held-verdicts.md`, Simulation section).

## Main definitions

* `hosted r φ`: the stream of a host world with a locator on a simulated agent, when the host
  runs the closed simulation `φ` with probability `r`.
* `shutDown m s φ`: the same when the host shuts the simulation down after `m` steps with
  probability `s`.
* `normPred ν x b`: the next-symbol prediction after Solomonoff normalisation.
* `after x ψ`: the stream that shows `x` and then continues as `ψ` (a Boltzmann brain in the
  state `x`).
* `silent`: the machine that outputs nothing.

## Main results

Simulations (§6.2):

* `cond_mixture_hosted`: **closed simulation.** In any mixture of the bare simulation and host
  worlds that run it with any probabilities, the prediction after a nonempty history is that of
  the simulation. Whether anybody runs it does not enter. This holds by construction: every
  hypothesis of such a mixture is a multiple of `φ` after the history.
* `posterior_hosted`: the posterior weights of the program families are frozen at
  `a i * r i`, normalised: no history tells the agent "which computer it is in".
* `sum_posterior_hosted_le`, `sum_mul_twoPowNeg_KP_le`: **counting simulations.** The posterior
  probability of being one of any number of simulated copies is at most `W / (a₀ + W)`, with
  `W` the total prior weight of their locators; for indexed locators inside a host world of
  weight `c`, `W ≤ c` by Kraft's inequality. The bound does not grow with the number of copies.
* `cond_mixture_shutDown`, `normPred_mixture_shutDown`, `shutDown_factor_lt_one`: **shutting
  down.** In the semimeasure, a shutdown with probability `s` ends the stream with probability
  `s * a₁ / (a₀ + a₁)`, the posterior share of the host family. After Solomonoff normalisation
  the prediction is unchanged.
* `cond_mixture_openSimulation`, `ae_tendsto_posterior_host`: **open simulation.** One
  intervention by the host enters the prediction with the host family's prior share; under
  sustained intervention the posterior weight of the host family tends to `1`.
* `Universal.exists_M_eq_bare_add_hosted`, `share_hosted_div_share`: both families are
  components of every universal `M U`, with shares in a ratio that no history changes.

Boltzmann brains (§6.1):

* `cond_mixture_of_split`: if after `x` every hypothesis is a combination of "continue like Bob
  on his planet" and "continue like a Boltzmann brain", the mixture gives the second weight
  `V / (U * φ x + V)`.
* `cond_mixture_boltzmann`: for a scanning locator on `T` records of which `N` are copies of
  `x`, that weight is `N * (aS / T) / (aP * φ x + N * (aS / T))`.
* `mixture_const_fin`, `ae_tendsto_posterior_planet`: for *thermal* records the scanning
  locator's statistics do not depend on the number of records, and the planet hypothesis gets
  posterior weight `1` in the limit, almost surely.
* `half_le_boltzmann_weight`, `boltzmann_weight_mono`, `boltzmann_example`: for records that are
  copies of `x` in more than thermal proportion the weight grows with their number and exceeds
  `1/2` once `N * (aS / T) ≥ aP * φ x`.

## Fidelity

* **Source claims.** §6.1: "naive counting would suggest that `P(y|x) ≈ 10⁹⁰ P(z|x)` … this is
  incorrect: the two probabilities above are equal to conditional algorithmic probability;
  counting numbers of objects in some universe is completely irrelevant, and the probabilities
  are independent of the cosmological model." For the scanning locator `f_BB`: "`m_i(x)`, the
  probability that `f_BB` will actually produce `x` by mere chance, is combinatorially small,
  certainly much smaller than `P_p^{3rd}(x)`. This means that `m_i` will definitely not be
  dominating the sum". For the locator `f'_BB` that searches for `x`: "`m_j(x) = 1`. However …
  `f'_BB` must contain a complete description of `x`, and so `K(P'^{BB}_{3rd}) ≥ K(x)`".
  §6.2: "starting a computer simulation does not 'bring an observer into existence', and
  shutting down a simulation does not 'kill' the simulated observer"; scenario (2), "`P(y|x)`
  would also be as large if we decided not to implement the specific simulation"; open
  simulations: "we become part of the relevant computational process and will gain causal
  influence".
* **Proved, for mixtures of the families modelled here.** None of these results controls the
  rest of `M U`; Müller's claims also need the modelled families to dominate it (his Theorem
  4.4 and Observation 5.3), which is not proved here.
  - Scenario (2) for closed simulations (`cond_mixture_hosted`), for all weights. By
    construction: the bare simulation and every host world show a multiple of `φ`
    (see Assumed), so the statement is `cond_mixture_of_proportional`.
  - The open case at the two ends of the "gradual transition" of his footnote 24:
    `cond_mixture_openSimulation` (one intervention enters damped by the host family's prior
    share `a₁ / (a₀ + a₁)`, not by the size of the intervention) and
    `ae_tendsto_posterior_host` (sustained intervention).
  - The Boltzmann-brain conclusion for the scanning locator on thermal fluctuations
    (`ae_tendsto_posterior_planet`), which is his "`m_i(x)` is combinatorially small". That it
    holds for every number `T` of records is by construction (`mixture_const_fin`: all records
    have the same statistics); the content is the merging of the posterior.
* **Where the claims of §6 come from** (no error of the source is shown).
  1. "Shutting down does not kill" is true in his theory because Postulates 3.2 use the
     normalised `P`, as he says himself (Figure 4: "according to Postulates 3.2, Bob1st must
     transition into some other observer state next … This is formally reflected by the fact
     that the distribution generated by `f_B` will be a semimeasure, not a measure").
     `normPred_mixture_shutDown` is that statement for the two-family mixture. In the
     unnormalised `M` the stream ends with probability `s * a₁ / (a₀ + a₁)`
     (`cond_mixture_shutDown`, `shutDown_factor_lt_one`). So the claim rests on the
     normalisation and on the bare simulation being a hypothesis that does not stop.
  2. "Counting … is completely irrelevant, and the probabilities are independent of the
     cosmological model" is not refuted here. His `P(· | x)` is the conditional of `M` and has
     no cosmological model as a parameter; in this file a cosmology is one hypothesis of the
     mixture. `cond_mixture_boltzmann` shows that the mixture does not compute the naive count
     he rejects (`N` copies against one Bob, `N / (N + 1)`): the scanning hypothesis enters
     through `m_i(x) = N / T`, the probability that the scan shows `x`, with weight
     `N * (aS / T) / (aP * φ x + N * (aS / T))`. This is the quantity his own argument uses
     ("`m_i(x)` … is combinatorially small"). His conclusion follows when
     `N / T ≪ (aP / aS) * φ x`, which holds for thermal records. His summary sentence omits
     this premise: a hypothesis whose records show `x` in a proportion
     `N / T ≥ (aP / aS) * φ x` gets weight at least `1/2` (`half_le_boltzmann_weight`), and the
     weight is monotone in `N` for fixed `T` (`boltzmann_weight_mono`). Records in that
     proportion are not thermal fluctuations, so this lies outside his scenario.
  3. For the searching locator `f'_BB`, `cond_mixture_of_split` gives the odds
     `aH / (aP * φ x)` against the planet. His bound `K ≥ K(x)` gives `aH ≤ 2^{-K(x)}`, and that
     need not be small compared with `aP * φ x`: when the planet hypothesis is the best
     compression of `x`, `aP * φ x` is of the order of `M(x)`, and `2^{-K(x)}` is below `M(x)`
     only by the gap between prefix and monotone complexity. The conclusion needs the extra
     cost of `f'_BB` over the planet model, a constant; he writes "Observation 5.3 suggests".
     This file proves only the odds formula.
* **Assumed.** Closed simulations display exactly the bare statistics `φ` (his "typical
  instance"); the records of a cosmology other than the copies of `x` never show `x`; weights
  are arbitrary (universally quantified) except in `sum_mul_twoPowNeg_KP_le` and the `M U`
  results, where they are code weights.
* **Excluded.** Observation 5.3 (zombies while the agent is "still very simple"); the ethical
  conclusions; any identification of the weights with `2^{-K}` beyond Kraft's inequality. For
  `M U` only the existence of the two components and their frozen ratio is shown; the rest of
  `M U` is not controlled (see `SOA.Stream.UniversalMixture`, "What is not claimed").
* **Negative tests.** `shutDown_factor_lt_one` (the unnormalised prediction does change);
  `boltzmann_example` (the weight formula when the premise `N / T ≪ (aP / aS) * φ x` fails; with
  `N = T = 1` it is the hypothesis "`x`, then `ψ`" at prior weight `1/2`, so nothing is counted).
* **Non-vacuity.** `Universal.exists_M_eq_bare_add_hosted` realises the bare and hosted
  families by machines; `boltzmann_example` instantiates `cond_mixture_boltzmann`'s weight.

## References

* M. P. Müller, *Law without law: from observer states to physics via algorithmic information
  theory*, Quantum 4, 301 (2020), arXiv:1712.01826. Read: §§5.1–5.2, §6.
* S. Armstrong, *Stream of Observations Assumption* (`source/post.md`), for the mixture view.
-/

open scoped ENNReal
open Filter Topology MeasureTheory

namespace SOA.Stream

variable {α : Type*} {ι : Type*}

/-! ### Hypotheses that agree, or split in two, after a history -/

section Split

variable {a : ι → ℝ≥0∞} {ν : ι → List α → ℝ≥0∞} {φ ψ : List α → ℝ≥0∞} {x : List α}

/-- **Program families that display the same process predict alike.** If after the history `x`
every hypothesis of a mixture is a multiple `u i` of one semimeasure `φ`, the mixture predicts
like `φ`, whatever the prior weights `a i` and the factors `u i` are. -/
theorem cond_mixture_of_proportional (u : ι → ℝ≥0∞)
    (hprop : ∀ i t, ν i (x ++ t) = u i * φ (x ++ t)) (h0 : ∑' i, a i * u i ≠ 0)
    (htop : ∑' i, a i * u i ≠ ⊤) (t : List α) : cond (mixture a ν) x t = cond φ x t := by
  have e : ∀ t, mixture a ν (x ++ t) = (∑' i, a i * u i) * φ (x ++ t) := fun t => by
    rw [mixture, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by rw [hprop, mul_assoc]
  have e0 := e []
  rw [List.append_nil] at e0
  rw [cond, cond, e, e0, ENNReal.mul_div_mul_left _ _ h0 htop]

/-- In the situation of `cond_mixture_of_proportional` the posterior weights do not depend on the
history: they are `a i * u i`, normalised. -/
theorem posterior_of_proportional (u : ι → ℝ≥0∞) (hprop : ∀ i, ν i x = u i * φ x)
    (hφ0 : φ x ≠ 0) (hφtop : φ x ≠ ⊤) (i : ι) :
    posterior a ν i x = a i * u i / ∑' j, a j * u j := by
  have e : mixture a ν x = (∑' i, a i * u i) * φ x := by
    rw [mixture, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i => by rw [hprop, mul_assoc]
  rw [posterior, e, hprop, ← mul_assoc, ENNReal.mul_div_mul_right _ _ hφ0 hφtop]

/-- **Two continuations.** Suppose that after the history `x` every hypothesis of a mixture is a
combination `u i * φ (x ++ t) + v i * ψ t` of "continue as `φ` does" and "continue with the
process `ψ`". Then the mixture predicts the convex combination of the two continuations with
weight `V / (U * φ x + V)` on `ψ`, where `U = ∑ a i * u i` and `V = ∑ a i * v i`. -/
theorem cond_mixture_of_split (u v : ι → ℝ≥0∞) (hψ : ψ [] = 1)
    (hsplit : ∀ i t, ν i (x ++ t) = u i * φ (x ++ t) + v i * ψ t) (hφ0 : φ x ≠ 0)
    (hφtop : φ x ≠ ⊤) (t : List α) :
    cond (mixture a ν) x t =
      (∑' i, a i * u i) * φ x / ((∑' i, a i * u i) * φ x + ∑' i, a i * v i) * cond φ x t +
        (∑' i, a i * v i) / ((∑' i, a i * u i) * φ x + ∑' i, a i * v i) * ψ t := by
  have e : ∀ t, mixture a ν (x ++ t) =
      (∑' i, a i * u i) * φ (x ++ t) + (∑' i, a i * v i) * ψ t := fun t => by
    rw [mixture, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
    exact tsum_congr fun i => by rw [hsplit]; ring
  have e0 := e []
  rw [List.append_nil, hψ, mul_one] at e0
  rw [cond, e, e0, ENNReal.add_div]
  congr 1
  · simp only [cond, div_eq_mul_inv]
    calc (∑' i, a i * u i) * φ (x ++ t) * ((∑' i, a i * u i) * φ x + ∑' i, a i * v i)⁻¹
        = (∑' i, a i * u i) * φ (x ++ t) * ((∑' i, a i * u i) * φ x + ∑' i, a i * v i)⁻¹ *
            (φ x * (φ x)⁻¹) := by rw [ENNReal.mul_inv_cancel hφ0 hφtop, mul_one]
      _ = _ := by ring
  · simp only [div_eq_mul_inv]
    ring

/-- The weight on the alternative continuation is monotone in the alternative's prior mass. -/
theorem div_add_le_div_add {c y w : ℝ≥0∞} (h : y ≤ w) (hc0 : c ≠ 0) (hc : c ≠ ⊤) (hw : w ≠ ⊤) :
    y / (c + y) ≤ w / (c + w) := by
  have h1 : c + w ≠ 0 := fun h' => hc0 (add_eq_zero.1 h').1
  have h2 : c + w ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hc, hw⟩
  have e : w / (c + w) * (c + y) = w * (c + y) / (c + w) := by
    simp only [div_eq_mul_inv]
    ring
  refine ENNReal.div_le_of_le_mul ?_
  rw [e, ENNReal.le_div_iff_mul_le (Or.inl h1) (Or.inl h2)]
  calc y * (c + w) = y * c + y * w := mul_add _ _ _
    _ ≤ w * c + w * y := add_le_add (mul_le_mul_left h c) (mul_comm y w).le
    _ = w * (c + y) := (mul_add _ _ _).symm

/-- When the alternative's prior mass is at least the main hypothesis's share, the alternative
gets weight at least `1/2`. -/
theorem half_le_div_add {c V : ℝ≥0∞} (h : c ≤ V) (hV0 : V ≠ 0) (hV : V ≠ ⊤) :
    2⁻¹ ≤ V / (c + V) := by
  calc (2⁻¹ : ℝ≥0∞) = V / (V + V) := by
        rw [← two_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero)
          (Or.inl ENNReal.ofNat_ne_top), mul_assoc, ENNReal.inv_mul_cancel hV0 hV, mul_one]
    _ ≤ V / (c + V) := ENNReal.div_le_div_left (add_le_add_left h _) _

end Split

/-! ### A simulation and a host world that may run it -/

section Hosted

/-- The stream of a host world with a locator on a simulated agent: with probability `r` the
host runs the (closed) simulation, whose statistics are `φ`; otherwise the locator finds nothing
and the stream is empty. -/
noncomputable def hosted (r : ℝ≥0∞) (φ : List α → ℝ≥0∞) : List α → ℝ≥0∞
  | [] => 1
  | b :: t => r * φ (b :: t)

variable {r : ℝ≥0∞} {φ : List α → ℝ≥0∞}

@[simp] theorem hosted_nil : hosted r φ [] = 1 := rfl

theorem hosted_of_ne_nil {h : List α} (hh : h ≠ []) : hosted r φ h = r * φ h := by
  cases h with
  | nil => exact absurd rfl hh
  | cons b t => rfl

theorem isSemimeasure_hosted (hr : r ≤ 1) (hφ : IsSemimeasure φ) : IsSemimeasure (hosted r φ) where
  nil_le := le_rfl
  superadditive h s := by
    have e : ∀ b, hosted r φ (h ++ [b]) = r * φ (h ++ [b]) := fun b =>
      hosted_of_ne_nil (by simp)
    simp only [e]
    rw [← Finset.mul_sum]
    cases h with
    | nil =>
      exact (mul_le_mul' hr ((hφ.superadditive [] s).trans hφ.nil_le)).trans (by simp)
    | cons b t => exact mul_le_mul_right (hφ.superadditive _ s) _

variable {a : ι → ℝ≥0∞} {x : List α}

/-- **A closed simulation predicts the same whether or not anybody runs it.** In a mixture of
host worlds that run the simulation `φ` with probabilities `r i` (the bare simulation is
`r i = 1`), the prediction after a nonempty history is that of `φ`, for all prior weights and all
`r i`. By construction: every hypothesis here is a multiple of `φ` on nonempty histories, so this
is `cond_mixture_of_proportional`. It says nothing about hypotheses outside the two families. -/
theorem cond_mixture_hosted (r : ι → ℝ≥0∞) (φ : List α → ℝ≥0∞) (hx : x ≠ [])
    (h0 : ∑' i, a i * r i ≠ 0) (htop : ∑' i, a i * r i ≠ ⊤) (t : List α) :
    cond (mixture a fun i => hosted (r i) φ) x t = cond φ x t :=
  cond_mixture_of_proportional r (fun _ _ => hosted_of_ne_nil (by simp [hx])) h0 htop t

/-- **No history tells the simulated agent which program family it is in.** The posterior weight
of the host world `i` is `a i * r i`, normalised, after every nonempty history. -/
theorem posterior_hosted (r : ι → ℝ≥0∞) (hx : x ≠ []) (hφ0 : φ x ≠ 0) (hφtop : φ x ≠ ⊤) (i : ι) :
    posterior a (fun i => hosted (r i) φ) i x = a i * r i / ∑' j, a j * r j :=
  posterior_of_proportional r (fun _ => hosted_of_ne_nil hx) hφ0 hφtop i

/-- **The number of simulations is bounded by their prior mass.** Let `i₀` be the bare
simulation and `s` any finite set of host-world locators on simulated copies. The posterior
probability of being one of the copies in `s` is at most `W / (a i₀ + W)`, where `W` is the
total prior weight of the locators in `s`, however many they are. -/
theorem sum_posterior_hosted_le (r : ι → ℝ≥0∞) (hr : ∀ i, r i ≤ 1) (hx : x ≠ []) (hφ0 : φ x ≠ 0)
    (hφtop : φ x ≠ ⊤) {i₀ : ι} (s : Finset ι) (hi₀ : i₀ ∉ s) (hr₀ : r i₀ = 1) (ha₀ : a i₀ ≠ 0)
    (ha₀' : a i₀ ≠ ⊤) (hs : ∑ i ∈ s, a i ≠ ⊤) :
    ∑ i ∈ s, posterior a (fun i => hosted (r i) φ) i x ≤
      (∑ i ∈ s, a i) / (a i₀ + ∑ i ∈ s, a i) := by
  classical
  simp only [posterior_hosted r hx hφ0 hφtop, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have hY : ∑ i ∈ s, a i * r i ≤ ∑ i ∈ s, a i :=
    Finset.sum_le_sum fun i _ => (mul_le_mul_right (hr i) _).trans (mul_one _).le
  have hZ : a i₀ + ∑ i ∈ s, a i * r i ≤ ∑' j, a j * r j := by
    have := sum_le_tsum (f := fun j => a j * r j) (insert i₀ s)
    rwa [Finset.sum_insert hi₀, hr₀, mul_one] at this
  exact (ENNReal.div_le_div_left hZ _).trans (div_add_le_div_add hY ha₀ ha₀' hs)

end Hosted

/-- **Kraft's bound on the prior mass of indexed locators.** If the locator on the `j`-th copy has
the weight `c * 2^{-K(j)}` of a prefix code for `j` inside a host world of weight `c`, any
number of them have total weight at most `c`. -/
theorem sum_mul_twoPowNeg_KP_le {J : Type} [Primcodable J] (V : SOA.Solomonoff.PrefixMachine J)
    (c : ℝ≥0∞) (s : Finset J) : ∑ j ∈ s, c * SOA.Solomonoff.twoPowNeg (V.KP j) ≤ c := by
  rw [← Finset.mul_sum]
  calc c * ∑ j ∈ s, SOA.Solomonoff.twoPowNeg (V.KP j) ≤ c * 1 :=
        mul_le_mul_right ((sum_le_tsum s).trans V.tsum_twoPowNeg_KP_le_one) _
    _ = c := mul_one c

/-! ### Shutting a simulation down -/

section ShutDown

/-- The stream of a host world that runs the simulation `φ` and shuts it down after `m` steps
with probability `s`: the stream then ends. -/
noncomputable def shutDown (m : ℕ) (s : ℝ≥0∞) (φ : List α → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  if h.length ≤ m then φ h else (1 - s) * φ h

theorem isSemimeasure_shutDown (m : ℕ) (s : ℝ≥0∞) {φ : List α → ℝ≥0∞} (hφ : IsSemimeasure φ) :
    IsSemimeasure (shutDown m s φ) where
  nil_le := by simpa [shutDown] using hφ.nil_le
  superadditive h S := by
    have h1 : (1 - s) ≤ 1 := tsub_le_self
    simp only [shutDown, List.length_append, List.length_singleton]
    by_cases hm : h.length + 1 ≤ m
    · have hm' : h.length ≤ m := by omega
      simp only [hm, hm', ↓reduceIte]
      exact hφ.superadditive h S
    · simp only [hm, ↓reduceIte]
      rw [← Finset.mul_sum]
      split_ifs
      · exact (mul_le_mul' h1 (hφ.superadditive h S)).trans (by simp)
      · exact mul_le_mul_right (hφ.superadditive h S) _

/-- **Shutting down, in the semimeasure.** Mix the bare simulation (weight `a₀`) with the host
world that shuts it down after `m` steps with probability `s` (weight `a₁`). For a history `x`
of at most `m` steps, every continuation beyond step `m` has its probability multiplied by
`(a₀ + a₁ (1 - s)) / (a₀ + a₁)`: the stream ends with probability `s * a₁ / (a₀ + a₁)`. -/
theorem cond_mixture_shutDown (a₀ a₁ : ℝ≥0∞) (m : ℕ) (s : ℝ≥0∞) (φ : List α → ℝ≥0∞)
    {x t : List α} (hx : x.length ≤ m) (ht : m < (x ++ t).length) (h0 : a₀ + a₁ ≠ 0)
    (htop : a₀ + a₁ ≠ ⊤) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then shutDown m s φ else φ)) x t =
      (a₀ + a₁ * (1 - s)) / (a₀ + a₁) * cond φ x t := by
  simp only [cond, mixture, tsum_bool, Bool.cond_false, Bool.cond_true, shutDown, hx,
    not_le.2 ht, ↓reduceIte]
  have e1 : a₀ * φ (x ++ t) + a₁ * ((1 - s) * φ (x ++ t)) =
      (a₀ + a₁ * (1 - s)) * φ (x ++ t) := by ring
  have e2 : a₀ * φ x + a₁ * φ x = (a₀ + a₁) * φ x := by ring
  rw [e1, e2]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl htop)]
  ring

/-- The factor of `cond_mixture_shutDown` is below `1` whenever the host family has weight and
the shutdown has positive probability: in the semimeasure, shutting down does end the stream
with positive probability. -/
theorem shutDown_factor_lt_one {a₀ a₁ s : ℝ≥0∞} (ha₀ : a₀ ≠ ⊤) (ha₁ : a₁ ≠ 0) (ha₁' : a₁ ≠ ⊤)
    (hs : s ≠ 0) : (a₀ + a₁ * (1 - s)) / (a₀ + a₁) < 1 := by
  have h1 : (1 : ℝ≥0∞) - s < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hs
  have h2 : a₁ * (1 - s) < a₁ := by
    simpa using ENNReal.mul_lt_mul_right ha₁ ha₁' h1
  have h3 : a₀ + a₁ * (1 - s) < a₀ + a₁ := ENNReal.add_lt_add_left ha₀ h2
  have h0 : a₀ + a₁ ≠ 0 := fun h => ha₁ (add_eq_zero.1 h).2
  have htop : a₀ + a₁ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ha₀, ha₁'⟩
  exact (ENNReal.div_lt_iff (Or.inl h0) (Or.inl htop)).2 (by rwa [one_mul])

variable [Fintype α]

/-- The **Solomonoff normalisation** of the next-symbol prediction of `ν` after `x` (Müller's
algorithmic prior `P(b | x)`): the prediction conditioned on the stream continuing. -/
noncomputable def normPred (ν : List α → ℝ≥0∞) (x : List α) (b : α) : ℝ≥0∞ :=
  cond ν x [b] / ∑ b', cond ν x [b']

theorem normPred_eq_of_forall_mul {ν φ : List α → ℝ≥0∞} {x : List α} {k : ℝ≥0∞} (hk0 : k ≠ 0)
    (hk : k ≠ ⊤) (h : ∀ b, cond ν x [b] = k * cond φ x [b]) (b : α) :
    normPred ν x b = normPred φ x b := by
  simp only [normPred, h]
  rw [← Finset.mul_sum, ENNReal.mul_div_mul_left _ _ hk0 hk]

/-- **Shutting down, after Solomonoff normalisation.** The normalised prediction at the step
where the host world may shut the simulation down is that of the simulation itself, for every
shutdown probability `s` and all weights. -/
theorem normPred_mixture_shutDown (a₀ a₁ : ℝ≥0∞) (s : ℝ≥0∞) (φ : List α → ℝ≥0∞) {x : List α}
    (ha₀ : a₀ ≠ 0) (htop : a₀ + a₁ ≠ ⊤) (b : α) :
    normPred (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then shutDown x.length s φ else φ)) x b = normPred φ x b := by
  have h0 : a₀ + a₁ ≠ 0 := fun h => ha₀ (add_eq_zero.1 h).1
  refine normPred_eq_of_forall_mul (k := (a₀ + a₁ * (1 - s)) / (a₀ + a₁)) ?_ ?_
    (fun b => cond_mixture_shutDown a₀ a₁ x.length s φ le_rfl (by simp) h0 htop) b
  · exact ENNReal.div_ne_zero.2 ⟨fun h => ha₀ (add_eq_zero.1 h).1, htop⟩
  · refine ENNReal.div_ne_top (ne_top_of_le_ne_top htop ?_) h0
    exact add_le_add_right ((mul_le_mul_right tsub_le_self _).trans (mul_one _).le) _

/-- `normPred (M U)` is the transition probability `SOA.Solomonoff.normCond U` of Müller's
algorithmic prior. -/
theorem normPred_M {β : Type} [Primcodable β] [Fintype β] (U : SOA.Solomonoff.MonoMachine β)
    {x : List β} (hx : SOA.Solomonoff.M U x ≠ 0) (b : β) :
    normPred (SOA.Solomonoff.M U) x b = SOA.Solomonoff.normCond U x b := by
  have htop : SOA.Solomonoff.M U x ≠ ⊤ := (isSemimeasure_M U).ne_top x
  have key := ENNReal.mul_div_mul_right (SOA.Solomonoff.M U (x ++ [b]))
    (∑ i, SOA.Solomonoff.M U (x ++ [i])) (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 hx)
  simp only [normPred, cond, div_eq_mul_inv, SOA.Solomonoff.normCond]
  rw [← Finset.sum_mul]
  calc SOA.Solomonoff.M U (x ++ [b]) * (SOA.Solomonoff.M U x)⁻¹ *
        ((∑ i, SOA.Solomonoff.M U (x ++ [i])) * (SOA.Solomonoff.M U x)⁻¹)⁻¹
      = SOA.Solomonoff.M U (x ++ [b]) * (SOA.Solomonoff.M U x)⁻¹ /
          ((∑ i, SOA.Solomonoff.M U (x ++ [i])) * (SOA.Solomonoff.M U x)⁻¹) := by
        rw [div_eq_mul_inv]
    _ = SOA.Solomonoff.M U (x ++ [b]) / ∑ i, SOA.Solomonoff.M U (x ++ [i]) := key
    _ = _ := div_eq_mul_inv _ _

end ShutDown

/-! ### Open simulations -/

section Open

/-- **One intervention.** Let the bare simulation follow the rule `κ` (weight `a₀`), and let the
host world intervene at step `m`, where its locator shows the rule `κ'` of the host's choosing
(weight `a₁`). At that step the mixture predicts the prior-weighted average of `κ` and `κ'`: the
host's choice enters with the factor `a₁ / (a₀ + a₁)`, and no earlier history changes it. -/
theorem cond_mixture_openSimulation [Fintype α] (κ κ' : Kernel α) (a₀ a₁ : ℝ≥0∞) {x : List α}
    (h0 : κ.pathProb x ≠ 0) (b : α) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (κ.exceptAt κ' x.length).pathProb else κ.pathProb)) x [b] =
      (a₀ * κ x b + a₁ * κ' x b) / (a₀ + a₁) :=
  Kernel.cond_mixture_exceptOn_singleton a₀ a₁ (Kernel.notMem_length_eq_of_prefix le_rfl) rfl h0 b

/-- **Sustained intervention.** If the stream is generated by the host-driven rule `κ'` and that
rule keeps differing from the bare simulation `κ` (one-step affinities at depth `k` at most `ρ k`
with `∏ ρ k → 0`), the posterior weight of the host family tends to `1` almost surely: the host
world becomes part of the process that determines the agent's predictions. -/
theorem ae_tendsto_posterior_host (κ κ' : Kernel Bool) (hκ' : κ'.IsStochastic) {ρ : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hgap : ∀ x, Kernel.affinity κ' κ x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) {a₀ a₁ : ℝ≥0∞}
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁ ≠ ⊤) (ha₀ : a₀ ≠ ⊤) :
    ∀ᵐ z ∂κ'.law, Tendsto (fun n => posterior (fun i : Bool => bif i then a₀ else a₁)
      (fun i => bif i then κ.pathProb else κ'.pathProb) false (z.take n)) atTop (𝓝 1) :=
  Kernel.ae_tendsto_posterior_one hκ' hρ0 hgap hρ ha₁ ha₁' ha₀

end Open

/-! ### Boltzmann brains -/

section Boltzmann

variable [DecidableEq α]

/-- The stream that shows the history `x` and then continues with the process `ψ`: a Boltzmann
brain in the observer state `x`, or a locator that is told to find `x`. -/
noncomputable def after : List α → (List α → ℝ≥0∞) → List α → ℝ≥0∞
  | [], ψ, h => ψ h
  | _ :: _, _, [] => 1
  | a :: x, ψ, b :: h => if b = a then after x ψ h else 0

theorem after_append (x : List α) (ψ : List α → ℝ≥0∞) (t : List α) :
    after x ψ (x ++ t) = ψ t := by
  induction x with
  | nil => rfl
  | cons a x ih => simpa [after] using ih

theorem isSemimeasure_after {ψ : List α → ℝ≥0∞} (hψ : IsSemimeasure ψ) (x : List α) :
    IsSemimeasure (after x ψ) := by
  induction x with
  | nil => exact hψ
  | cons a x ih =>
    refine ⟨le_rfl, fun h s => ?_⟩
    cases h with
    | nil =>
      simp only [List.nil_append, after]
      rw [Finset.sum_ite_eq']
      split_ifs
      exacts [ih.nil_le, zero_le]
    | cons b h =>
      simp only [List.cons_append, after]
      split_ifs
      · exact ih.superadditive h s
      · simp

/-- **Boltzmann brains in a mixture.** One hypothesis (weight `aP`) follows Bob on his planet,
with statistics `φ`. A scanning locator (weight `aS`) picks one of `T` records uniformly; `N` of
the records are Boltzmann brains in Bob's state `x`, which then experience `ψ`, and the others
never show `x`. After `x`, the mixture predicts the Boltzmann-brain continuation `ψ` with weight
`N * (aS / T) / (aP * φ x + N * (aS / T))`. -/
theorem cond_mixture_boltzmann (aP aS : ℝ≥0∞) (φ ψ : List α → ℝ≥0∞) {x : List α} (hx : x ≠ [])
    (hψ : ψ [] = 1) {N T : ℕ} (hN : N ≤ T) (hφ0 : φ x ≠ 0) (hφtop : φ x ≠ ⊤) (t : List α) :
    cond (mixture (Sum.elim (fun _ : Unit => aP) fun _ : Fin T => aS / T)
        (Sum.elim (fun _ => φ) fun j => if (j : ℕ) < N then after x ψ else hosted 0 φ)) x t =
      aP * φ x / (aP * φ x + N * (aS / T)) * cond φ x t +
        N * (aS / T) / (aP * φ x + N * (aS / T)) * ψ t := by
  have hsplit : ∀ (i : Unit ⊕ Fin T) (t : List α),
      (Sum.elim (fun _ => φ) fun j : Fin T => if (j : ℕ) < N then after x ψ else hosted 0 φ) i
          (x ++ t) =
        Sum.elim (fun _ => 1) (fun _ => 0) i * φ (x ++ t) +
          Sum.elim (fun _ => 0) (fun j : Fin T => if (j : ℕ) < N then (1 : ℝ≥0∞) else 0) i *
            ψ t := by
    rintro (_ | j) t
    · simp
    · by_cases hj : (j : ℕ) < N
      · simp [hj, after_append]
      · simp [hj, hosted_of_ne_nil (r := 0) (φ := φ) (h := x ++ t) (by simp [hx])]
  have hU : ∑' i : Unit ⊕ Fin T, Sum.elim (fun _ : Unit => aP) (fun _ : Fin T => aS / T) i *
      Sum.elim (fun _ => (1 : ℝ≥0∞)) (fun _ => 0) i = aP := by
    rw [tsum_fintype, Fintype.sum_sum_type]
    simp
  have hV : ∑' i : Unit ⊕ Fin T, Sum.elim (fun _ : Unit => aP) (fun _ : Fin T => aS / T) i *
      Sum.elim (fun _ => (0 : ℝ≥0∞)) (fun j : Fin T => if (j : ℕ) < N then 1 else 0) i =
      N * (aS / T) := by
    rw [tsum_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inr, mul_ite,
      mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hN,
      nsmul_eq_mul]
  have := cond_mixture_of_split (a := Sum.elim (fun _ : Unit => aP) fun _ : Fin T => aS / T)
    _ _ hψ hsplit hφ0 hφtop t
  rwa [hU, hV] at this

/-- **The proportion of copies among the records matters.** In `cond_mixture_boltzmann`, if the
copies of `x` are a large enough fraction of the records, `aP * φ x ≤ N * (aS / T)`, the mixture
gives the Boltzmann-brain continuation weight at least `1/2`. For thermal records the fraction
is far below this threshold. -/
theorem half_le_boltzmann_weight {aP aS φx : ℝ≥0∞} {N T : ℕ} (h : aP * φx ≤ N * (aS / T))
    (h0 : (N : ℝ≥0∞) * (aS / T) ≠ 0) (htop : (N : ℝ≥0∞) * (aS / T) ≠ ⊤) :
    2⁻¹ ≤ N * (aS / T) / (aP * φx + N * (aS / T)) :=
  half_le_div_add h h0 htop

/-- The weight of the Boltzmann-brain continuation is monotone in the number of copies. -/
theorem boltzmann_weight_mono {aP aS φx : ℝ≥0∞} {N N' T : ℕ} (h : N ≤ N') (h0 : aP * φx ≠ 0)
    (htop : aP * φx ≠ ⊤) (htop' : (N' : ℝ≥0∞) * (aS / T) ≠ ⊤) :
    N * (aS / T) / (aP * φx + N * (aS / T)) ≤ N' * (aS / T) / (aP * φx + N' * (aS / T)) :=
  div_add_le_div_add (mul_le_mul_left (by exact_mod_cast h) _) h0 htop htop'

/-- An instance of `half_le_boltzmann_weight`: one record, which is a copy of `x`; equal weights
`1/2` for the planet and the scan; and `φ x = 1/2`. The Boltzmann-brain continuation then has
weight at least `1/2` (it is `2/3`). With `N = T = 1` the scan is the hypothesis "`x`, then `ψ`"
at prior weight `1/2`: nothing is counted. Hand-picked numbers. -/
theorem boltzmann_example :
    (2⁻¹ : ℝ≥0∞) ≤ (1 : ℕ) * (2⁻¹ / (1 : ℕ)) / (2⁻¹ * 2⁻¹ + (1 : ℕ) * (2⁻¹ / (1 : ℕ))) := by
  refine half_le_boltzmann_weight ?_ (by simp) (by simp)
  simpa using mul_le_mul_right (show (2⁻¹ : ℝ≥0∞) ≤ 1 by simp) 2⁻¹

omit [DecidableEq α] in
/-- A scanning locator on `T` records that all have the same statistics `ψ` has the statistics
`ψ`, whatever `T` is: the number of records does not enter. -/
theorem mixture_const_fin {T : ℕ} (hT : T ≠ 0) (ψ : List α → ℝ≥0∞) :
    mixture (fun _ : Fin T => (T : ℝ≥0∞)⁻¹) (fun _ => ψ) = ψ := by
  funext h
  rw [mixture, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hT) (ENNReal.natCast_ne_top T),
    one_mul]

/-- **Thermal Boltzmann brains are zombies, whatever their number.** Let Bob's planet follow the
stochastic rule `κ`, and let a scanning locator pick one of `T` thermal records, each a fair-coin
sequence (so about `T * 2^{-|x|}` of them are copies of any state `x`). If `κ` keeps differing
from the fair coin, then along almost every history of Bob the posterior weight of the planet
hypothesis tends to `1`, for every `T` and all weights. That `T` does not enter is by
construction (`mixture_const_fin`); the convergence is `Kernel.ae_tendsto_posterior_one`. -/
theorem ae_tendsto_posterior_planet (κ : Kernel Bool) (hκ : κ.IsStochastic) {ρ : ℕ → ℝ}
    (hρ0 : ∀ k, 0 ≤ ρ k) (hgap : ∀ x, Kernel.affinity κ halfer x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) {aP aS : ℝ≥0∞}
    (hP : aP ≠ 0) (hP' : aP ≠ ⊤) (hS : aS ≠ ⊤) {T : ℕ} (hT : T ≠ 0) :
    ∀ᵐ z ∂κ.law, Tendsto (fun n => posterior (fun i : Bool => bif i then aS else aP)
      (fun i => bif i then mixture (fun _ : Fin T => (T : ℝ≥0∞)⁻¹) (fun _ => halfer.pathProb)
        else κ.pathProb) false (z.take n)) atTop (𝓝 1) := by
  rw [mixture_const_fin hT]
  exact Kernel.ae_tendsto_posterior_one hκ hρ0 hgap hρ hP hP' hS

end Boltzmann

/-! ### The two families inside a universal `M` -/

section Universal

open SOA.Solomonoff

variable {β : Type} [Primcodable β]

/-- The machine that outputs nothing. -/
def silent : MonoMachine β where
  run _ := []
  mono _ _ _ := List.prefix_refl _
  comp := Computable.const []

theorem M_silent {h : List β} (hh : h ≠ []) : M (silent : MonoMachine β) h = 0 := by
  have : Produces (silent : MonoMachine β) h = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, hn⟩ => hh (List.prefix_nil.1 hn)
  rw [M, this, measure_empty]

/-- **A host world that may run a simulation, as a machine.** The machine that reads one bit and
runs `T` if it is `true`, and outputs nothing otherwise, has the semimeasure
`hosted (1/2) (M T)`. -/
theorem M_switch_silent (T : MonoMachine β) (h : List β) :
    M (switch 1 silent T) h = hosted 2⁻¹ (M T) h := by
  rw [M_switch, pow_one, ENNReal.one_sub_inv_two]
  cases h with
  | nil => simp [ENNReal.inv_two_add_inv_two]
  | cons b t => rw [M_silent (by simp), mul_zero, zero_add]; rfl

/-- **Both program families sit inside a universal `M`.** For a universal machine `U` and a
simulation `T` there are code lengths `k₁`, `k₂` with
`M U = 2^{-k₁} * M T + 2^{-k₂} * hosted (1/2) (M T) + ρ` for a semimeasure `ρ`: the bare
simulation and a host world that runs it on a coin flip. -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_bare_add_hosted {U : MonoMachine β}
    (hU : Universal U) (T : MonoMachine β) :
    ∃ (k₁ k₂ : ℕ) (ρ : List β → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k₁ * M T h + 2⁻¹ ^ k₂ * hosted 2⁻¹ (M T) h + ρ h := by
  obtain ⟨k₁, k₂, ρ, hρ, h⟩ := hU.exists_M_eq_add_add T (switch 1 silent T)
  exact ⟨k₁, k₂, ρ, hρ, fun x => by rw [h x, M_switch_silent]⟩

/-- **Frozen odds inside `M U`.** In any `ν` that contains the bare simulation with weight `c₁`
and the host world with weight `c₂`, the shares of the two components after a nonempty history
are in the ratio `c₂ * r / c₁`, whatever the history is. -/
theorem share_hosted_div_share {ν φ : List α → ℝ≥0∞} {c₁ c₂ r : ℝ≥0∞} {h : List α} (hh : h ≠ [])
    (hφ0 : φ h ≠ 0) (hφtop : φ h ≠ ⊤) (hν0 : ν h ≠ 0) (hνtop : ν h ≠ ⊤) :
    share ν (hosted r φ) c₂ h / share ν φ c₁ h = c₂ * r / c₁ := by
  simp only [share, hosted_of_ne_nil hh, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hν0)) (Or.inr (ENNReal.inv_ne_zero.2 hνtop)),
    inv_inv, ENNReal.mul_inv (Or.inr hφtop) (Or.inr hφ0)]
  calc c₂ * (r * φ h) * (ν h)⁻¹ * (c₁⁻¹ * (φ h)⁻¹ * ν h)
      = c₂ * r * c₁⁻¹ * (φ h * (φ h)⁻¹) * (ν h * (ν h)⁻¹) := by ring
    _ = c₂ * r * c₁⁻¹ := by
        rw [ENNReal.mul_inv_cancel hφ0 hφtop, ENNReal.mul_inv_cancel hν0 hνtop, mul_one, mul_one]

end Universal

end SOA.Stream
