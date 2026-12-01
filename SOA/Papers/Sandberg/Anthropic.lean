import SOA.Papers.Olum.Population

/-!
# Anthropic updates on an uncertain Drake equation

Sandberg, Drexler and Ord compute the prior probability that the galaxy contains no (other)
civilisation when the parameters of the Drake equation are uncertain, and update it on the Fermi
observation. They do not update on our own existence. This file does, with the address bridge
(SIA) and the census bridge (SSA) of `SOA.Stream.Experiment`.

A *galaxy model* has finitely many parameter values `θ` with a prior, and for each `θ` a
distribution `count θ` of the number `k` of civilisations in the galaxy. A civilisation is
*alone* when `k = 1`. Its population model has the worlds `(θ, k)` and two classes of observer,
"alone" and "not alone". `GalaxyModel.ofSites` is the Drake-like case: `n + 1` sites, each
inhabited independently with probability `p θ`.

## Main results

* `GalaxyModel.sia_alone_eq`: under SIA, `P(alone | I exist) = E[P_θ(k = 1)] / E[E_θ k]`.
* `GalaxyModel.ssa_alone_eq`: under SSA, `P(alone | I exist) = E[P_θ(k = 1)] / E[P_θ(k ≥ 1)]`.
* `GalaxyModel.sia_alone_le_inv_mean`: **under SIA the probability of being alone is at most
  `1 / E[N]`**, the reciprocal of the prior mean number of civilisations. The mean is what the
  point-estimate computation uses; the heavy lower tail of `N`, which is what dissolves the
  paradox in the paper, does not enter.
* `GalaxyModel.sia_alone_le_ssa_alone`: SIA makes being alone at most as likely as SSA does.
* `GalaxyModel.sia_eq_ssa_alone`: after the full observation "I exist and I am alone" the two
  agree on the worlds, and `GalaxyModel.sum_sia_alone`: the posterior of the parameter is the
  prior reweighted by `P_θ(k = 1)`.
* `GalaxyModel.sia_alone_ofSites`, `GalaxyModel.sia_alone_ofSites_le`: for independent sites,
  SIA gives `E[p (1 - p)^n] / E[p]`, which is at most the paper's value `E[(1 - p)^n]` (the
  prior probability that the other `n` sites are empty).
* `GalaxyModel.one_ofSites`: for independent sites `P_θ(k = 1) = (n + 1) p (1 - p)^n`. So the
  posterior of the parameter after "I exist and I am alone" is the paper's Fermi update
  (likelihood `(1 - p)^n`) times the factor `p` for our own existence.
* `exampleSites_noUpdate`, `exampleSites_sia`: a prior under which the paper's probability of an
  empty galaxy is `1/2` and the SIA probability of being alone is `0`.

## Fidelity

* **Source.** Sandberg, Drexler, Ord (2018): "we find a substantial ex ante probability of there
  being no other intelligent life in our observable universe"; §3.1 mentions observer selection
  only for the timing of abiogenesis (Carter and McCrea). The paper makes no SIA or SSA update;
  the results here are additions, not claims of the paper, and they show no error in it.
* **Reading of `sia_alone_le_inv_mean`.** The paper's dissolution is that an empty galaxy is
  "not at all unlikely ex ante". The SIA value bounded here is the same ex ante quantity (the
  probability of being alone before the Fermi observation is made) after an update on our own
  existence, and it is at most `1 / E[N]` (`4 · 10⁻⁸` for the paper's mean of `2.7 · 10⁷`, a
  number not derived here). After the Fermi observation the two bridges agree
  (`sia_eq_ssa_alone`). The bound depends on the assumptions below.
* **Proved.** The formulas and inequalities above, for every prior and (except the `ofSites`
  results) every family of count distributions.
* **Assumed.** One galaxy and nothing outside it; "alone" means exactly one civilisation, so
  the Fermi observation is taken as perfect; an observer is a civilisation.
* **Not shown.** That the census value approaches the paper's `E[(1 - p)^n]` in a universe of
  many galaxies. In one galaxy it does not: conditioning on somebody existing removes the
  parameter values with `N ≪ 1`, which carry the paper's result.
* **Negative test.** `exampleSites_noUpdate`, `exampleSites_sia`: the inequality
  `sia_alone_ofSites_le` is far from an equality in general, so the paper's value does not
  approximate the SIA value: the two can be `1/2` and `0`.
* **Non-vacuity.** `GalaxyModel.ofSites` is a galaxy model (`sum_binomial`), and `exampleSites`
  instantiates it.

## References

* A. Sandberg, E. Drexler, T. Ord, *Dissolving the Fermi paradox*, arXiv:1806.02404 (2018).
* K. D. Olum, *The doomsday argument and the number of possible observers*, Philosophical
  Quarterly 52 (2002) 164–184, arXiv:gr-qc/0009081, for SIA as used here.
-/

open scoped ENNReal
open Finset

namespace SOA.Stream

/-- A galaxy with an uncertain parameter: a prior on the parameter values and, for each value, a
distribution of the number of civilisations (at most `n + 1`). -/
structure GalaxyModel (Θ : Type*) [Fintype Θ] (n : ℕ) where
  /-- The prior probability of each parameter value. -/
  prior : Θ → ℝ≥0∞
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ θ, prior θ = 1
  /-- The probability of `k` civilisations when the parameter is `θ`. -/
  count : Θ → Fin (n + 2) → ℝ≥0∞
  /-- For each parameter value the counts have a probability distribution. -/
  sum_count : ∀ θ, ∑ k, count θ k = 1

namespace GalaxyModel

variable {Θ : Type*} [Fintype Θ] {n : ℕ} (G : GalaxyModel Θ n)

/-- The population model of a galaxy model. The worlds are the pairs (parameter, number of
civilisations); the class `true` is "alone" and the class `false` is "not alone". -/
noncomputable def toPopulation : PopulationModel (Θ × Fin (n + 2)) Bool where
  prior w := G.prior w.1 * G.count w.1 w.2
  sum_prior := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, G.sum_count, mul_one, G.sum_prior]
  pop w c := bif c then (if (w.2 : ℕ) = 1 then 1 else 0) else (if 2 ≤ (w.2 : ℕ) then w.2 else 0)

/-- The expected number of civilisations when the parameter is `θ`. -/
noncomputable def mean (θ : Θ) : ℝ≥0∞ := ∑ k : Fin (n + 2), G.count θ k * ((k : ℕ) : ℝ≥0∞)

/-- The probability of exactly one civilisation when the parameter is `θ`. -/
def one (θ : Θ) : ℝ≥0∞ := G.count θ 1

/-- The probability of at least one civilisation when the parameter is `θ`. -/
noncomputable def occupied (θ : Θ) : ℝ≥0∞ :=
  ∑ k : Fin (n + 2), if (k : ℕ) = 0 then 0 else G.count θ k

theorem one_le_one (θ : Θ) : G.one θ ≤ 1 :=
  G.sum_count θ ▸ Finset.single_le_sum (f := G.count θ) (fun _ _ => zero_le) (mem_univ 1)

theorem occupied_le_mean (θ : Θ) : G.occupied θ ≤ G.mean θ :=
  Finset.sum_le_sum fun k _ => by
    split_ifs with h
    · exact zero_le
    · calc G.count θ k = G.count θ k * 1 := (mul_one _).symm
        _ ≤ G.count θ k * ((k : ℕ) : ℝ≥0∞) :=
          mul_le_mul_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h) _

theorem total_toPopulation (w : Θ × Fin (n + 2)) : G.toPopulation.total univ w = w.2 := by
  simp only [PopulationModel.total, toPopulation, Fintype.sum_bool, Bool.cond_true,
    Bool.cond_false]
  split_ifs <;> omega

private theorem sum_alone :
    ∑ w, G.toPopulation.prior w * (G.toPopulation.pop w true : ℝ≥0∞) =
      ∑ θ, G.prior θ * G.one θ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_eq_single (1 : Fin (n + 2))]
  · simp [toPopulation, one]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (by simpa using h))
    simp [toPopulation, this]
  · simp

private theorem sum_alone_div :
    ∑ w, G.toPopulation.prior w *
        ((G.toPopulation.pop w true : ℝ≥0∞) / G.toPopulation.total univ w) =
      ∑ θ, G.prior θ * G.one θ := by
  rw [← G.sum_alone]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [G.total_toPopulation]
  by_cases h : (w.2 : ℕ) = 1
  · simp [toPopulation, h]
  · simp [toPopulation, h]

private theorem sum_total :
    ∑ w, G.toPopulation.prior w * (G.toPopulation.total univ w : ℝ≥0∞) =
      ∑ θ, G.prior θ * G.mean θ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [G.total_toPopulation]
    exact mul_assoc _ _ _

private theorem sum_occupied :
    ∑ w, G.toPopulation.prior w * (if G.toPopulation.total univ w = 0 then 0 else 1) =
      ∑ θ, G.prior θ * G.occupied θ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [occupied, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [G.total_toPopulation]
  split_ifs <;> simp [toPopulation]

/-- **SIA: the probability of being alone, given that I exist**, is the prior probability of
exactly one civilisation over the prior mean number of civilisations. -/
theorem sia_alone_eq (h : List Bool) :
    (G.toPopulation.toExperiment univ).addressBridge.normalizedRule h true =
      (∑ θ, G.prior θ * G.one θ) / ∑ θ, G.prior θ * G.mean θ := by
  rw [PopulationModel.normalizedRule_address, G.sum_alone, G.sum_total]

/-- **SSA: the probability of being alone, given that I exist**, is the prior probability of
exactly one civilisation over the prior probability of at least one. -/
theorem ssa_alone_eq (h : List Bool) :
    (G.toPopulation.toExperiment univ).censusBridge.normalizedRule h true =
      (∑ θ, G.prior θ * G.one θ) / ∑ θ, G.prior θ * G.occupied θ := by
  rw [PopulationModel.normalizedRule_census, G.sum_alone_div, G.sum_occupied]

/-- **Under SIA the probability of being alone is at most the reciprocal of the prior mean
number of civilisations.** -/
theorem sia_alone_le_inv_mean (h : List Bool) :
    (G.toPopulation.toExperiment univ).addressBridge.normalizedRule h true ≤
      (∑ θ, G.prior θ * G.mean θ)⁻¹ := by
  rw [G.sia_alone_eq, ← one_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [← G.sum_prior]
  exact Finset.sum_le_sum fun θ _ => (mul_le_mul_right (G.one_le_one θ) _).trans (mul_one _).le

/-- SIA makes being alone at most as likely as SSA does. -/
theorem sia_alone_le_ssa_alone (h : List Bool) :
    (G.toPopulation.toExperiment univ).addressBridge.normalizedRule h true ≤
      (G.toPopulation.toExperiment univ).censusBridge.normalizedRule h true := by
  rw [G.sia_alone_eq, G.ssa_alone_eq]
  exact ENNReal.div_le_div_left
    (Finset.sum_le_sum fun θ _ => mul_le_mul_right (G.occupied_le_mean θ) _) _

/-- **After the full observation the bridges agree.** Given "I exist and I am alone", SIA and
SSA give the same posterior over the worlds. -/
theorem sia_eq_ssa_alone : G.toPopulation.sia true = G.toPopulation.ssa univ true := by
  rw [PopulationModel.sia, PopulationModel.ssa]
  congr 1
  funext w
  rw [G.total_toPopulation]
  by_cases h : (w.2 : ℕ) = 1
  · simp [toPopulation, h]
  · simp [toPopulation, h]

/-- The posterior of the parameter after "I exist and I am alone": the prior reweighted by the
probability of exactly one civilisation. -/
theorem sum_sia_alone (θ : Θ) :
    ∑ k, G.toPopulation.sia true (θ, k) = tilt G.prior G.one θ := by
  simp only [PopulationModel.sia, tilt, div_eq_mul_inv]
  rw [G.sum_alone, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (1 : Fin (n + 2))]
  · simp [toPopulation, one]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (by simpa using h))
    simp [toPopulation, this]
  · simp

end GalaxyModel

/-! ### Independent sites -/

/-- The binomial probability of `k` inhabited sites out of `n + 1`, each inhabited with
probability `p`. -/
noncomputable def binomial (n : ℕ) (p : ℝ≥0∞) (k : Fin (n + 2)) : ℝ≥0∞ :=
  ((n + 1).choose k : ℝ≥0∞) * p ^ (k : ℕ) * (1 - p) ^ (n + 1 - k)

theorem sum_binomial (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) : ∑ k, binomial n p k = 1 := by
  have h := add_pow p (1 - p) (n + 1)
  rw [add_tsub_cancel_of_le hp, one_pow] at h
  refine (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((n + 1).choose k : ℝ≥0∞) * p ^ k *
    (1 - p) ^ (n + 1 - k)) (n + 2)).trans (Eq.trans ?_ h.symm)
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sum_binomial_mul (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∑ k, binomial n p k * ((k : ℕ) : ℝ≥0∞) = (n + 1) * p := by
  refine (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((n + 1).choose k : ℝ≥0∞) * p ^ k *
    (1 - p) ^ (n + 1 - k) * (k : ℝ≥0∞)) (n + 2)).trans ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have h := add_pow p (1 - p) n
  rw [add_tsub_cancel_of_le hp, one_pow] at h
  calc ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) *
        (1 - p) ^ (n + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ≥0∞)
      = ∑ k ∈ range (n + 1), (n + 1) * p * (p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ≥0∞)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hc : ((n + 1 : ℕ) : ℝ≥0∞) * (n.choose k : ℝ≥0∞) =
            ((n + 1).choose (k + 1) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n k
        rw [Nat.add_sub_add_right, pow_succ]
        calc ((n + 1).choose (k + 1) : ℝ≥0∞) * (p ^ k * p) * (1 - p) ^ (n - k) *
              ((k + 1 : ℕ) : ℝ≥0∞)
            = ((n + 1).choose (k + 1) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) *
                (p * (p ^ k * (1 - p) ^ (n - k))) := by ring
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * (n.choose k : ℝ≥0∞) * (p * (p ^ k * (1 - p) ^ (n - k))) := by
              rw [hc]
          _ = _ := by push_cast; ring
    _ = (n + 1) * p := by rw [← Finset.mul_sum, ← h, mul_one]

namespace GalaxyModel

variable {Θ : Type*} [Fintype Θ]

/-- The Drake-like galaxy: `n + 1` sites, each inhabited independently with the uncertain
probability `p θ`. -/
noncomputable def ofSites (n : ℕ) (prior : Θ → ℝ≥0∞) (hprior : ∑ θ, prior θ = 1) (p : Θ → ℝ≥0∞)
    (hp : ∀ θ, p θ ≤ 1) : GalaxyModel Θ n where
  prior := prior
  sum_prior := hprior
  count θ := binomial n (p θ)
  sum_count θ := sum_binomial n (hp θ)

variable (n : ℕ) (prior : Θ → ℝ≥0∞) (hprior : ∑ θ, prior θ = 1) (p : Θ → ℝ≥0∞)
  (hp : ∀ θ, p θ ≤ 1)

theorem mean_ofSites (θ : Θ) : (ofSites n prior hprior p hp).mean θ = (n + 1) * p θ :=
  sum_binomial_mul n (hp θ)

theorem one_ofSites (θ : Θ) :
    (ofSites n prior hprior p hp).one θ = (n + 1) * (p θ * (1 - p θ) ^ n) := by
  simp only [one, ofSites, binomial, Fin.val_one, Nat.choose_one_right, pow_one,
    Nat.add_sub_cancel]
  push_cast
  ring

/-- **SIA for independent sites**: the probability of being alone, given that I exist, is
`E[p (1 - p)^n] / E[p]`. -/
theorem sia_alone_ofSites (h : List Bool) :
    ((ofSites n prior hprior p hp).toPopulation.toExperiment univ).addressBridge.normalizedRule h
        true = (∑ θ, prior θ * (p θ * (1 - p θ) ^ n)) / ∑ θ, prior θ * p θ := by
  rw [sia_alone_eq]
  simp only [mean_ofSites, one_ofSites]
  have e1 : ∑ θ, (ofSites n prior hprior p hp).prior θ * ((n + 1 : ℝ≥0∞) * (p θ * (1 - p θ) ^ n)) =
      (n + 1 : ℝ≥0∞) * ∑ θ, prior θ * (p θ * (1 - p θ) ^ n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by simp only [ofSites]; ring
  have e2 : ∑ θ, (ofSites n prior hprior p hp).prior θ * ((n + 1 : ℝ≥0∞) * p θ) =
      (n + 1 : ℝ≥0∞) * ∑ θ, prior θ * p θ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by simp only [ofSites]; ring
  rw [e1, e2, ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]

/-- **SIA makes being alone less likely than the prior probability that the other sites are
empty**: `E[p (1 - p)^n] / E[p] ≤ E[(1 - p)^n]`. -/
theorem sia_alone_ofSites_le (h : List Bool) :
    ((ofSites n prior hprior p hp).toPopulation.toExperiment univ).addressBridge.normalizedRule h
        true ≤ ∑ θ, prior θ * (1 - p θ) ^ n := by
  rw [sia_alone_ofSites]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact sum_mul_mul_le_of_antivary hprior fun θ θ' hle =>
    pow_le_pow_left' (tsub_le_tsub_left hle 1) n

end GalaxyModel

/-! ### An example -/

/-- A two-point prior on the site probability: `p = 0` or `p = 1`, with probability `1/2` each,
for `n + 2` sites. Hand-picked numbers. -/
noncomputable def exampleSites (n : ℕ) : GalaxyModel Bool (n + 1) :=
  GalaxyModel.ofSites (n + 1) (fun _ => 2⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]) (fun b => bif b then 1 else 0)
    (by rintro (_ | _) <;> simp)

/-- In the example, the prior probability that the other `n + 1` sites are empty (the quantity
of Sandberg, Drexler and Ord) is `1/2`. -/
theorem exampleSites_noUpdate (n : ℕ) :
    ∑ θ : Bool, (2⁻¹ : ℝ≥0∞) * (1 - (bif θ then (1 : ℝ≥0∞) else 0)) ^ (n + 1) = 2⁻¹ := by
  simp

/-- In the example, the SIA probability of being alone is `0`. -/
theorem exampleSites_sia (n : ℕ) (h : List Bool) :
    ((exampleSites n).toPopulation.toExperiment univ).addressBridge.normalizedRule h true = 0 := by
  rw [exampleSites, GalaxyModel.sia_alone_ofSites]
  simp

end SOA.Stream
