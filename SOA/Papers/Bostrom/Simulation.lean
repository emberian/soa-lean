import SOA.Papers.Olum.Population

set_option autoImplicit false

/-!
# Bostrom's simulation argument: the trilemma and the bland indifference principle

N. Bostrom, *Are You Living in a Computer Simulation?*, Philosophical Quarterly 53 (2003)
243–255, doi:10.1111/1467-9213.00309 (read at `source/canon/bostrom2003.txt`).

## The trilemma (§IV)

With `f_P` the fraction of civilisations reaching a posthuman stage, `f_I` the fraction of those
interested in ancestor-simulations, `N_I` the average number of simulations such a civilisation
runs, and every simulation holding as many observers as an average pre-posthuman history,
Bostrom's `(*)` is `f_sim = f_P f_I N_I / (f_P f_I N_I + 1)` (`fsim`, derived from the counts in
`fsim_of_counts`). `trilemma`: for every `δ, ε > 0` there is an `M` such that `N_I ≥ M` forces
`f_P ≤ δ`, `f_I ≤ δ`, or `f_sim ≥ 1 - ε`.

## The bland indifference principle (§V) on population models

`(#) Cr(SIM | f_sim = x) = x`. Observers-like-you are a `SOA.Stream.PopulationModel W Bool`
whose class records whether an observer is simulated (`true`); the class is bookkeeping for the
hidden attribute, and nobody conditions on it. The credence of being simulated under a bridge
`b` is the probability that the observer whose stream `b` outputs is simulated,
`b.normalizedRule [] true` (`simCred`).

* `simCred_eq_of_proportional`: any bridge of any `SOA.Stream.Experiment` whose weight on
  simulated observers is the fraction `x` of its mass in every world with prior weight gives `x`.
* `simCred_census`: **the census bridge satisfies `(#)`**; `simCred_address`: **so does the
  address bridge (SIA)**, conditional on `f_sim = x` in every world with prior weight. They
  differ only unconditionally: the census averages the fraction over worlds, the address bridge
  averages the counts (`twoWorlds_census`: `1/4`, `twoWorlds_address`: `1/3`). Bostrom's `(#)`
  is conditional on `f_sim`, so it does not choose between them.
* `simCred_unequal_prices`: `(#)` does not force equal prices on observers: a bridge with weights
  `1, 3` on two unsimulated and `3, 1` on two simulated observers gives `f_sim = 1/2`. The
  general condition is proportionality.

## Fidelity

* `(*)` and the trilemma are arithmetic, proved as stated. `(#)` is stated by Bostrom as a
  constraint on credence; here it is a theorem for both bridges, with the conditioning on
  `f_sim = x` expressed as "every world with prior weight has `f_sim = x`" and with
  hypotheses that some observer exists (census: in every world with prior weight; address: in
  some). Negative test: `twoWorlds_census`, `twoWorlds_address` show that without the
  conditioning the two bridges disagree, so the hypothesis does work.
* The description-length treatment of simulated observers is `SOA.Papers.Muller.Exotic`.
-/

open Finset
open scoped ENNReal

namespace SOA.Papers.Bostrom.Simulation

open SOA.Stream

/-- Closes numeric goals in `ℝ≥0∞` built from numerals, `+`, `*`, `⁻¹`, `/`, via `ℝ`. -/
local macro "ennreal_arith" : tactic => `(tactic| (
  rw [← ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.add_eq_top]))

/-! ## The trilemma -/

/-- Bostrom's `(*)`: the fraction of observers with human-type experiences who are simulated. -/
noncomputable def fsim (fP fI NI : ℝ) : ℝ :=
  fP * fI * NI / (fP * fI * NI + 1)

/-- `(*)` from the counts: `f_P N H` simulated observers per `f_P N H + H` observers, with
`N = f_I N_I` and `H > 0` observers per history (simulated or not). -/
theorem fsim_of_counts (fP fI NI H : ℝ) (hH : 0 < H) (hx : 0 ≤ fP * fI * NI) :
    fP * (fI * NI) * H / (fP * (fI * NI) * H + H) = fsim fP fI NI := by
  have : fP * fI * NI + 1 ≠ 0 := by positivity
  rw [fsim, show fP * (fI * NI) * H + H = (fP * fI * NI + 1) * H by ring,
    show fP * (fI * NI) * H = fP * fI * NI * H by ring, mul_div_mul_right _ _ hH.ne']

/-- **Bostrom's trilemma.** For all `δ, ε > 0` there is an `M` such that if posthuman
civilisations run at least `M` simulations each, then `f_P ≤ δ` (1), `f_I ≤ δ` (2), or
`f_sim ≥ 1 - ε` (3). -/
theorem trilemma {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ fP fI NI : ℝ, M ≤ NI → fP ≤ δ ∨ fI ≤ δ ∨ 1 - ε ≤ fsim fP fI NI := by
  refine ⟨1 / (δ ^ 2 * ε), fun fP fI NI hN => ?_⟩
  by_cases hP : fP ≤ δ
  · exact Or.inl hP
  by_cases hI : fI ≤ δ
  · exact Or.inr (Or.inl hI)
  refine Or.inr (Or.inr ?_)
  push Not at hP hI
  have hM : 0 < 1 / (δ ^ 2 * ε) := by positivity
  have hx : 1 / ε ≤ fP * fI * NI := by
    have h1 : δ ^ 2 ≤ fP * fI := by nlinarith
    calc 1 / ε = δ ^ 2 * (1 / (δ ^ 2 * ε)) := by field_simp
      _ ≤ fP * fI * NI := by
        apply mul_le_mul h1 hN hM.le (by nlinarith)
  rw [fsim, le_div_iff₀ (by nlinarith [lt_of_lt_of_le (by positivity : 0 < 1 / ε) hx])]
  have : 1 ≤ ε * (fP * fI * NI) := by
    rw [div_le_iff₀ hε] at hx; linarith
  nlinarith

/-- Non-vacuity of `trilemma`'s third horn: a million simulations with `f_P = f_I = 1/2` give
`f_sim > 0.99`. -/
example : 99 / 100 < fsim (1 / 2) (1 / 2) 1000000 := by norm_num [fsim]

/-! ## The credence of being simulated -/

section Credence

variable {W O : Type*} [Fintype W] [Fintype O] {E : Experiment W O Bool}

/-- The credence of being simulated under the bridge `b`, when an observer reveals `true` iff it
is simulated: the probability that the stream `b` outputs is a simulated observer's. -/
noncomputable def simCred (b : E.Bridge) : ℝ≥0∞ := b.normalizedRule [] true

/-- **Proportional bridges satisfy `(#)`.** If in every world with prior weight the bridge's
weight on simulated observers is the fraction `x` of its mass, the credence is `x`. -/
theorem simCred_eq_of_proportional (b : E.Bridge) {x : ℝ≥0∞}
    (hprop : ∀ w, E.prior w ≠ 0 → b.emitIn w true = x * b.mass w)
    (h0 : ∑ w, E.prior w * b.mass w ≠ 0) : simCred b = x := by
  have hE : b.emit true = x * ∑ w, E.prior w * b.mass w := by
    rw [Experiment.Bridge.emit_eq_sum_emitIn, Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rcases eq_or_ne (E.prior w) 0 with hw | hw
    · simp [hw]
    · rw [hprop w hw]; ring
  have htop : ∑ w, E.prior w * b.mass w ≠ ⊤ := by
    rw [← Experiment.Bridge.sum_emit]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top b.sum_emit_le_one
  change b.emit true / ∑ a, b.emit a = x
  rw [Experiment.Bridge.sum_emit, hE, ENNReal.mul_div_cancel_right h0 htop]

end Credence

/-! ## `(#)` for the census and the address bridge -/

namespace PopulationModel

variable {W : Type*} [Fintype W] (M : SOA.Stream.PopulationModel W Bool)

/-- The total number of observers-like-you in `w`. -/
abbrev total (w : W) : ℕ := M.total univ w

/-- **The census bridge satisfies the bland indifference principle.** If every world with prior
weight has observers-like-you, a fraction `x` of whom are simulated, the census credence of
being simulated is `x`. -/
theorem simCred_census {x : ℝ≥0∞} (hne : ∀ w, M.prior w ≠ 0 → M.total univ w ≠ 0)
    (hfrac : ∀ w, M.prior w ≠ 0 → (M.pop w true : ℝ≥0∞) / M.total univ w = x) :
    (M.toExperiment univ).censusBridge.normalizedRule [] true = x := by
  rw [M.normalizedRule_census true []]
  have hden : ∑ w, M.prior w * (if M.total univ w = 0 then 0 else 1) = ∑ w, M.prior w := by
    refine sum_congr rfl fun w _ => ?_
    rcases eq_or_ne (M.prior w) 0 with hw | hw
    · simp [hw]
    · rw [ite_eq_right (hne w hw), mul_one]
  have hnum : ∑ w, M.prior w * ((M.pop w true : ℝ≥0∞) / M.total univ w) =
      ∑ w, M.prior w * x := by
    refine sum_congr rfl fun w _ => ?_
    rcases eq_or_ne (M.prior w) 0 with hw | hw
    · simp [hw]
    · rw [hfrac w hw]
  rw [hden, hnum, ← Finset.sum_mul, M.sum_prior, one_mul, div_one]

/-- **The address bridge (SIA) satisfies the bland indifference principle too**, conditional on
`f_sim = x` in every world with prior weight, provided some world with prior weight has
observers-like-you. -/
theorem simCred_address {x : ℝ≥0∞}
    (hfrac : ∀ w, M.prior w ≠ 0 → (M.pop w true : ℝ≥0∞) = x * M.total univ w)
    (h0 : ∑ w, M.prior w * M.total univ w ≠ 0) :
    (M.toExperiment univ).addressBridge.normalizedRule [] true = x := by
  rw [M.normalizedRule_address true []]
  have hnum : ∑ w, M.prior w * (M.pop w true : ℝ≥0∞) = x * ∑ w, M.prior w * M.total univ w := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rcases eq_or_ne (M.prior w) 0 with hw | hw
    · simp [hw]
    · rw [hfrac w hw]; ring
  have htop : ∑ w, M.prior w * (M.total univ w : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun w _ => ENNReal.mul_ne_top (M.prior_ne_top w) (by simp)
  rw [hnum, ENNReal.mul_div_cancel_right h0 htop]

end PopulationModel

/-! ## Unconditionally the census and the address bridge differ -/

/-- Two equiprobable worlds: in `false` one unsimulated observer, in `true` one unsimulated and
one simulated. -/
noncomputable def twoWorlds : SOA.Stream.PopulationModel Bool Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  pop w c := if c then (if w then 1 else 0) else 1

theorem twoWorlds_total (w : Bool) : (twoWorlds.total univ w : ℝ≥0∞) = bif w then 2 else 1 := by
  cases w <;> simp [SOA.Stream.PopulationModel.total, twoWorlds]

/-- **Census: `1/4`**, the average over the worlds of `f_sim` (`0` and `1/2`). -/
theorem twoWorlds_census :
    (twoWorlds.toExperiment univ).censusBridge.normalizedRule [] true = 4⁻¹ := by
  rw [twoWorlds.normalizedRule_census true [], Fintype.sum_bool, Fintype.sum_bool]
  have h1 : (twoWorlds.total univ true : ℝ≥0∞) = 2 := twoWorlds_total true
  have h2 : (twoWorlds.total univ false : ℝ≥0∞) = 1 := twoWorlds_total false
  have h1' : twoWorlds.total univ true ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  have h2' : twoWorlds.total univ false ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  simp only [h1, h2, h1', h2', ite_false]
  simp only [twoWorlds, ite_true, Nat.cast_one, Nat.cast_zero, Bool.false_eq_true, ite_false,
    mul_one, mul_zero, add_zero, ENNReal.inv_two_add_inv_two, div_one]
  ennreal_arith

/-- **Address bridge: `1/3`**, the expected number of simulated observers over the expected
number of observers. -/
theorem twoWorlds_address :
    (twoWorlds.toExperiment univ).addressBridge.normalizedRule [] true = 3⁻¹ := by
  rw [twoWorlds.normalizedRule_address true [], Fintype.sum_bool, Fintype.sum_bool,
    twoWorlds_total, twoWorlds_total]
  simp only [twoWorlds, ite_true, Nat.cast_one, Nat.cast_zero, Bool.false_eq_true, ite_false,
    mul_one, mul_zero, add_zero, Bool.cond_true, Bool.cond_false]
  ennreal_arith

/-! ## `(#)` does not force equal prices -/

/-- Four observers in one world; observers `2` and `3` are simulated. -/
noncomputable def fourObservers : Experiment Unit (Fin 4) Bool where
  prior _ := 1
  sum_prior := by simp
  alive _ := univ
  reveal _ o := decide (2 ≤ o.val)

/-- Weights `1, 3` on the unsimulated and `3, 1` on the simulated observers (out of `8`). -/
noncomputable def unequalPrices : fourObservers.Bridge where
  sel _ o := ![1, 3, 3, 1] o / 8
  sum_le_one _ := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  sel_eq_zero _ o ho := absurd (mem_univ o) ho

/-- **`(#)` with unequal prices**: the credence of being simulated is `f_sim = 1/2`. -/
theorem simCred_unequal_prices : simCred unequalPrices = 2⁻¹ := by
  refine simCred_eq_of_proportional unequalPrices (fun w _ => ?_) ?_
  · simp only [Experiment.Bridge.emitIn, Experiment.Bridge.mass, unequalPrices, fourObservers,
      Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    simp only [div_eq_mul_inv]
    rw [show (3 : ℝ≥0∞) * 8⁻¹ + 8⁻¹ = 4 * 8⁻¹ by ring,
      show (8⁻¹ + 3 * 8⁻¹ + 3 * 8⁻¹ + 8⁻¹ : ℝ≥0∞) = 8 * 8⁻¹ by ring, ← mul_assoc]
    congr 1
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · simp [Experiment.Bridge.mass, unequalPrices, fourObservers, Fin.sum_univ_four]

#print axioms trilemma
#print axioms simCred_eq_of_proportional
#print axioms PopulationModel.simCred_census
#print axioms PopulationModel.simCred_address
#print axioms twoWorlds_census
#print axioms twoWorlds_address
#print axioms simCred_unequal_prices

end SOA.Papers.Bostrom.Simulation
