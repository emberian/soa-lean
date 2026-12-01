import SOA.Multiverse

/-!
# Bostrom's anthropic problems as bridge statements

The canonical problems of N. Bostrom, *Anthropic Bias: Observation Selection Effects in Science
and Philosophy* (Routledge, 2002; chapters 6, 7 and 9, read at
`anthropic-principle.com/anthropic-bias/`), in the language of `SOA.General`: worlds `W` with a
prior `μ`, a bridge `b.sel w o`, and the posteriors `labelPost` (from "I am observer `o`") and
`post` (from a history `h`). The census bridge on a reference class `R` is SSA(`R`)
(`labelPost_censusBridge`), the fixed-address bridge is SIA (`labelPost_addressBridge`).

All verdicts are stated as **odds** between two worlds: `priorOdds μ w₁ w₂ = μ{w₁}/μ{w₂}`,
`labelOdds`, `postOdds`. The general lemmas are `labelOdds_eq` and `postOdds_eq` (normalisation
cancels), `labelOdds_censusBridge` (census multiplies by `|R w₂|/|R w₁|`) and
`labelOdds_addressBridge` (address leaves the prior odds).

## Results

Factor by which each bridge multiplies the prior odds of world `w₁` against `w₂`:

| problem | census (SSA) | address (SIA) |
|---|---|---|
| Doomsday, rank `r` | `N w₂ / N w₁`: `doomsday_census` | `1`: `doomsday_address` |
| Doomsday, `Exclusive` history | same: `postOdds_censusBridge` | `1`: see † |
| Presumptuous Philosopher | `1`: `presumptuous_census` | `|R w₁|/|R w₂|`: `presumptuous_address` |
| Lazy Adam (past deer) | `(2 + M)/2`: `lazyAdam_census` | `1`: `lazyAdam_address` |
| UN++ (`k` bursts) | `m^{-k}`: `unpp_census_odds` | `1`: `unpp_address` |

† The census over the reference class the history gives you (`historyClass`) is the address
bridge at `o`: `postOdds_censusBridge_historyClass`.

Further results:

* Doomsday: strict shift `priorOdds_lt_doomsday_census`; on events, the address posterior is
  the prior (`doomsday_address_eq_prior`); Bostrom's numbers `1 : 19 ↦ 1000 : 19`
  (`doomsday_bostrom`); the mixture `a·census + c·address` gives the factor
  `(a/|R w₁| + c)/(a/|R w₂| + c)` (`labelOdds_censusAddressMix`); the census over the history's
  own reference class is SIA (`post_censusBridge_historyClass`).
* Presumptuous Philosopher: mixture factor `(a + c|R w₁|)/(a + c|R w₂|)`
  (`presumptuous_censusAddressMix`); the address bridge on `n` copies is a free copy index,
  factor `n` (`joint_addressBridge_copies`, `Multiverse.joint_freeCopiedBridge`).
* Lazy Adam: the census odds depend on the future plan (`lazyAdam_census_plan_dependent`) and
  `P(deer) → 1` as `M → ∞` (`tendsto_lazyAdam_census`).
* UN++ with independent `90%` bursts: `P(no burst) = (1 + 9/m)^{-n}` under the census
  (`unpp_census`), `→ 1` as `m → ∞` (`tendsto_unpp_census`); `(1/10)^n` under the address bridge
  (`unpp_address`).

`doomsday_bostrom_census_ne_address` checks on Bostrom's numbers that the two columns differ.

## What needs an extra assumption

* **Armstrong's "no Doomsday" (SOA post §2.1, §2.5).** A history that pins down your identity
  does *not* by itself remove the Doomsday shift: the history cancels from the posterior
  (`post_eq_labelPost_of_exclusive`) and the census odds remain (`postOdds_censusBridge`). The
  shift disappears exactly when the reference class is the one the history gives you (post
  §2.6), i.e. the observers who can have `h`: that census is the address bridge
  (`censusBridge_historyClass_sel`). In a mixture the factor sits strictly between `1` and the
  census factor, and no history moves the weights (`post_mix_of_exclusive`). So the SOA verdict
  "no Doomsday, no Adam & Eve, no UN++" holds under the additional assumption that census
  bridges over all humans carry negligible weight in `P_L`. Nothing here derives that from a
  universal machine.
* **SIA's factor in the Presumptuous Philosopher** needs the history to be shared by every
  observer with the same weight (`∀ o, K o h = k`): it counts observers who could be you. For a
  history that only you can have, the address bridge gives the prior conditioned on your
  existence (`doomsday_address`), with no population factor. Armstrong's SOA verdict
  (indifference) is the census column, or the mixture with `c ≪ a / |R w₂|`.
* **Adam & Eve, UN++** assume, as Bostrom does (ch. 9, footnote 2), that the plan fixes the
  population with certainty given the past event. The closed form for UN++ assumes independent
  bursts (`burstPrior`); the odds form `unpp_census_odds` holds for every prior.
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Bostrom

open SOA.General

variable {W O H : Type*}

/-! ## Odds -/

/-- Prior odds of world `w₁` against world `w₂`. -/
noncomputable def priorOdds [MeasurableSpace W] (μ : Measure W) (w₁ w₂ : W) : ℝ≥0∞ :=
  μ {w₁} / μ {w₂}

/-- Posterior odds of world `w₁` against world `w₂` from the bare fact "I am observer `o`". -/
noncomputable def labelOdds [MeasurableSpace W] (μ : Measure W) (b : Bridge W O) (o : O)
    (w₁ w₂ : W) : ℝ≥0∞ :=
  labelPost μ b o {w₁} / labelPost μ b o {w₂}

/-- Posterior odds of world `w₁` against world `w₂` given the history `h`. -/
noncomputable def postOdds [MeasurableSpace W] [Fintype O] (μ : Measure W) (b : Bridge W O)
    (K : O → H → ℝ≥0∞) (h : H) (w₁ w₂ : W) : ℝ≥0∞ :=
  post μ b K h {w₁} / post μ b K h {w₂}

/-- `(s₁ m₁) / (s₂ m₂) = (m₁ / m₂) (s₁ / s₂)` when `s₂` is neither `0` nor `∞`. -/
lemma mul_div_mul_eq_div_mul_div (s₁ s₂ m₁ m₂ : ℝ≥0∞) (hs0 : s₂ ≠ 0) (hst : s₂ ≠ ∞) :
    s₁ * m₁ / (s₂ * m₂) = m₁ / m₂ * (s₁ / s₂) := by
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hs0) (Or.inl hst)]
  ring

/-- Normalisation cancels in a ratio of posteriors. -/
lemma div_div_div_cancel (a c Z : ℝ≥0∞) (hZ0 : Z ≠ 0) (hZ : Z ≠ ∞) : a / Z / (c / Z) = a / c := by
  simp only [div_eq_mul_inv a Z, div_eq_mul_inv c Z]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 hZ) (ENNReal.inv_ne_top.2 hZ0)

/-- Label odds are ratios of `sel · o` weighted by the prior. -/
theorem labelOdds_eq [MeasurableSpace W] [MeasurableSingletonClass W] (μ : Measure W)
    (b : Bridge W O) (o : O) (w₁ w₂ : W) (hZ0 : ∫⁻ w, b.sel w o ∂μ ≠ 0)
    (hZ : ∫⁻ w, b.sel w o ∂μ ≠ ∞) :
    labelOdds μ b o w₁ w₂ = b.sel w₁ o * μ {w₁} / (b.sel w₂ o * μ {w₂}) := by
  rw [labelOdds, labelPost, labelPost, lintegral_singleton, lintegral_singleton,
    div_div_div_cancel _ _ _ hZ0 hZ]

/-- Posterior odds are ratios of `joint` weights. -/
theorem postOdds_eq [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H) (w₁ w₂ : W)
    (hZ0 : joint μ b K h Set.univ ≠ 0) (hZ : joint μ b K h Set.univ ≠ ∞) :
    postOdds μ b K h w₁ w₂ =
      (∑ o, b.sel w₁ o * K o h) * μ {w₁} / ((∑ o, b.sel w₂ o * K o h) * μ {w₂}) := by
  rw [postOdds, post, post, div_div_div_cancel _ _ _ hZ0 hZ, joint, joint, lintegral_singleton,
    lintegral_singleton]

/-! ## Census and address bridges on a population -/

section Population

theorem censusBridge_sel_le_one [DecidableEq O] (R : W → Finset O) (w : W) (o : O) :
    (censusBridge R).sel w o ≤ 1 := by
  simp only [censusBridge]
  split_ifs with h
  · exact ENNReal.inv_le_one.2 (by exact_mod_cast Finset.card_pos.2 ⟨o, h⟩)
  · exact zero_le_one

theorem lintegral_censusBridge_ne_top [MeasurableSpace W] [DecidableEq O] (μ : Measure W)
    [IsFiniteMeasure μ] (R : W → Finset O)
    (o : O) : ∫⁻ w, (censusBridge R).sel w o ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_
  calc ∫⁻ w, (censusBridge R).sel w o ∂μ ≤ ∫⁻ _, 1 ∂μ :=
        lintegral_mono fun w => censusBridge_sel_le_one R w o
    _ = μ Set.univ := by rw [lintegral_one]

theorem lintegral_sel_ne_zero [MeasurableSpace W] [MeasurableSingletonClass W] (μ : Measure W)
    (b : Bridge W O) (o : O) (w : W)
    (hs : b.sel w o ≠ 0) (hμ : μ {w} ≠ 0) : ∫⁻ w, b.sel w o ∂μ ≠ 0 := by
  refine (lt_of_lt_of_le ?_ (setLIntegral_le_lintegral {w} _)).ne'
  rw [lintegral_singleton]
  exact pos_iff_ne_zero.2 (mul_ne_zero hs hμ)

theorem censusBridge_sel_of_mem [DecidableEq O] (R : W → Finset O) {w : W} {o : O} (h : o ∈ R w) :
    (censusBridge R).sel w o = ((R w).card : ℝ≥0∞)⁻¹ := by
  simp [censusBridge, h]

/-- **Census (SSA) odds.** For an observer `o` in the reference class of both worlds, the census
bridge multiplies the prior odds of `w₁` against `w₂` by `|R w₂| / |R w₁|`: it favours the world
with the smaller reference class. -/
theorem labelOdds_censusBridge [MeasurableSpace W] [MeasurableSingletonClass W] [DecidableEq O]
    (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O) (o : O)
    {w₁ w₂ : W} (h₁ : o ∈ R w₁) (h₂ : o ∈ R w₂) (hμ : μ {w₁} ≠ 0) :
    labelOdds μ (censusBridge R) o w₁ w₂ = priorOdds μ w₁ w₂ * ((R w₂).card / (R w₁).card) := by
  have hc₂ : ((R w₂).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨o, h₂⟩).ne'
  rw [labelOdds_eq μ _ o w₁ w₂ (lintegral_sel_ne_zero μ _ o w₁
      (by rw [censusBridge_sel_of_mem R h₁]; simp) hμ) (lintegral_censusBridge_ne_top μ R o),
    censusBridge_sel_of_mem R h₁, censusBridge_sel_of_mem R h₂,
    mul_div_mul_eq_div_mul_div _ _ _ _ (by simp) (by simpa using hc₂), priorOdds]
  congr 1
  rw [div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]

/-- **Address (SIA) odds.** A fixed-address bridge leaves the prior odds between two worlds in
which `o` exists unchanged, however many other observers either world contains. -/
theorem labelOdds_addressBridge [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure W) [IsFiniteMeasure μ] (alive : W → O → Prop)
    [∀ w o, Decidable (alive w o)] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (o : O) {w₁ w₂ : W}
    (h₁ : alive w₁ o) (h₂ : alive w₂ o) (hμ : μ {w₁} ≠ 0) :
    labelOdds μ (addressBridge alive c) o w₁ w₂ = priorOdds μ w₁ w₂ := by
  have hZ : ∫⁻ w, (addressBridge alive c).sel w o ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (measure_ne_top μ Set.univ)) ?_
    calc ∫⁻ w, (addressBridge alive c).sel w o ∂μ ≤ ∫⁻ _, c ∂μ :=
          lintegral_mono fun w => by simp only [addressBridge]; split_ifs <;> simp
      _ = c * μ Set.univ := lintegral_const c
  rw [labelOdds_eq μ _ o w₁ w₂ (lintegral_sel_ne_zero μ _ o w₁ (by simp [addressBridge, h₁, hc0])
      hμ) hZ, priorOdds]
  simp only [addressBridge, h₁, h₂, ite_true]
  exact ENNReal.mul_div_mul_left _ _ hc0 hc

end Population

/-- `labelPost` only reads the bridge's weights on `o`. -/
theorem labelPost_congr_sel [MeasurableSpace W] (μ : Measure W) {b b' : Bridge W O} (o : O)
    (hb : ∀ w, b.sel w o = b'.sel w o) : labelPost μ b o = labelPost μ b' o := by
  funext E
  simp only [labelPost, hb]

/-- With an observer who exists in every world, the address bridge returns the prior. -/
theorem labelPost_addressBridge_eq_prior [MeasurableSpace W] (μ : Measure W)
    (alive : W → O → Prop) [∀ w o, Decidable (alive w o)] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (o : O) (hall : ∀ w, alive w o) (E : Set W) (hE : MeasurableSet E) :
    labelPost μ (addressBridge alive c) o E = μ E / μ Set.univ := by
  have hU : {w | alive w o} = Set.univ := Set.eq_univ_of_forall hall
  rw [labelPost_addressBridge μ alive c hc0 hc o (hU ▸ MeasurableSet.univ) E hE, siaPost, hU,
    Set.inter_univ]

/-! ## 1. The Doomsday argument (*Anthropic Bias*, ch. 6–7)

Worlds `W` with any prior `μ`; world `w` contains `N w` humans in total, with birth ranks
`0, …, N w - 1`. The observers are the birth ranks (`O = ℕ`), and the observer who learns her
birth rank `r` learns that she is observer `r`. -/

/-- The humans of world `w`, by birth rank. -/
def humans (N : W → ℕ) (w : W) : Finset ℕ := Finset.range (N w)

/-- "A human of birth rank `r` exists in `w`." -/
def rankAlive (N : W → ℕ) (w : W) (r : ℕ) : Prop := r < N w

instance (N : W → ℕ) (w : W) (r : ℕ) : Decidable (rankAlive N w r) :=
  inferInstanceAs (Decidable (r < N w))

/-- **Doomsday shift (SSA).** A census over all humans, for the human of birth rank `r`,
multiplies the prior odds of world `w₁` against world `w₂` by `N w₂ / N w₁`: Leslie's
calculation in *Anthropic Bias* ch. 6, eq. (#). -/
theorem doomsday_census [MeasurableSpace W] [MeasurableSingletonClass W] (μ : Measure W)
    [IsFiniteMeasure μ] (N : W → ℕ) (r : ℕ) {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂)
    (hμ : μ {w₁} ≠ 0) :
    labelOdds μ (censusBridge (humans N)) r w₁ w₂ = priorOdds μ w₁ w₂ * (N w₂ / N w₁) := by
  rw [labelOdds_censusBridge μ (humans N) r (Finset.mem_range.2 h₁) (Finset.mem_range.2 h₂) hμ]
  simp [humans]

/-- The Doomsday shift is strict towards the smaller population: if `N w₁ < N w₂` the census
posterior odds for `w₁` exceed the prior odds. -/
theorem priorOdds_lt_doomsday_census [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure W) [IsFiniteMeasure μ] (N : W → ℕ) (r : ℕ) {w₁ w₂ : W} (h₁ : r < N w₁)
    (hlt : N w₁ < N w₂) (hμ₁ : μ {w₁} ≠ 0) (hμ₂ : μ {w₂} ≠ 0) :
    priorOdds μ w₁ w₂ < labelOdds μ (censusBridge (humans N)) r w₁ w₂ := by
  rw [doomsday_census μ N r h₁ (h₁.trans hlt) hμ₁]
  have h0 : priorOdds μ w₁ w₂ ≠ 0 := ENNReal.div_ne_zero.2 ⟨hμ₁, measure_ne_top μ _⟩
  have ht : priorOdds μ w₁ w₂ ≠ ∞ := ENNReal.div_ne_top (measure_ne_top μ _) hμ₂
  have h1 : (1 : ℝ≥0∞) < (N w₂ : ℝ≥0∞) / N w₁ := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.one_ne_top) (Or.inl (ENNReal.natCast_ne_top _)),
      one_mul]
    exact_mod_cast hlt
  calc priorOdds μ w₁ w₂ = priorOdds μ w₁ w₂ * 1 := (mul_one _).symm
    _ < _ := ENNReal.mul_lt_mul_right h0 ht h1

/-- **No Doomsday shift (SIA).** The fixed-address bridge leaves the odds between any two worlds
in which rank `r` exists at their prior value. This is the exact cancellation of DA by SIA that
*Anthropic Bias* ch. 7 attributes to Kopf et al. (1994). -/
theorem doomsday_address [MeasurableSpace W] [MeasurableSingletonClass W] (μ : Measure W)
    [IsFiniteMeasure μ] (N : W → ℕ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (r : ℕ) {w₁ w₂ : W}
    (h₁ : r < N w₁) (h₂ : r < N w₂) (hμ : μ {w₁} ≠ 0) :
    labelOdds μ (addressBridge (rankAlive N) c) r w₁ w₂ = priorOdds μ w₁ w₂ :=
  labelOdds_addressBridge μ _ hc0 hc r h₁ h₂ hμ

/-- **No Doomsday shift (SIA), on events.** If every world has more than `r` humans, the address
bridge's posterior for the human of rank `r` is the prior, on every event. -/
theorem doomsday_address_eq_prior [MeasurableSpace W] (μ : Measure W) (N : W → ℕ) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (r : ℕ) (hr : ∀ w, r < N w) (E : Set W) (hE : MeasurableSet E) :
    labelPost μ (addressBridge (rankAlive N) c) r E = μ E / μ Set.univ :=
  labelPost_addressBridge_eq_prior μ _ hc0 hc r hr E hE

/-! ### Bostrom's numbers

`H₁`: 200 billion humans in total, prior 5%; `H₂`: 200 trillion, prior 95%; birth rank about
60 billion. The census turns prior odds `1 : 19` into `1000 : 19`, i.e. `P(H₁ | R) = 1000/1019
≈ 0.98` (*Anthropic Bias* ch. 6). -/

/-- A prior on two worlds: weight `p` on `true`, `q` on `false`. -/
noncomputable def boolPrior (p q : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + q • Measure.dirac false

@[simp] theorem boolPrior_true (p q : ℝ≥0∞) : boolPrior p q {true} = p := by
  simp [boolPrior]

@[simp] theorem boolPrior_false (p q : ℝ≥0∞) : boolPrior p q {false} = q := by
  simp [boolPrior]

theorem boolPrior_univ (p q : ℝ≥0∞) : boolPrior p q Set.univ = p + q := by
  simp [boolPrior]

theorem isFiniteMeasure_boolPrior {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    IsFiniteMeasure (boolPrior p q) :=
  ⟨by rw [boolPrior_univ]; exact ENNReal.add_lt_top.2 ⟨hp.lt_top, hq.lt_top⟩⟩

/-- Bostrom's prior: `P(H₁) = 5%` (`true`), `P(H₂) = 95%` (`false`). -/
noncomputable def bostromPrior : Measure Bool := boolPrior 20⁻¹ (19 / 20)

/-- Total humans: `2·10¹¹` under `H₁`, `2·10¹⁴` under `H₂`. -/
def bostromN (w : Bool) : ℕ := bif w then 200 * 10 ^ 9 else 200 * 10 ^ 12

instance : IsFiniteMeasure bostromPrior :=
  isFiniteMeasure_boolPrior (by simp) (ENNReal.div_ne_top (by simp) (by simp))

theorem doomsday_bostrom :
    labelOdds bostromPrior (censusBridge (humans bostromN)) (60 * 10 ^ 9) true false =
      1000 / 19 := by
  have hp : priorOdds bostromPrior true false = 1 / 19 := by
    rw [priorOdds, bostromPrior, boolPrior_true, boolPrior_false, div_eq_mul_inv (19 : ℝ≥0∞)]
    nth_rw 1 [← one_mul (20⁻¹ : ℝ≥0∞)]
    exact ENNReal.mul_div_mul_right _ _ (by simp) (by simp)
  rw [doomsday_census bostromPrior bostromN _ (by decide) (by decide) (by
      simp [bostromPrior]), hp]
  have hN : (bostromN false : ℝ≥0∞) = 1000 * bostromN true := by
    simp only [bostromN]; norm_num
  rw [hN, ENNReal.mul_div_cancel_right (by simp [bostromN]) (ENNReal.natCast_ne_top _),
    div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]

/-! ### Does a history that pins down your identity remove the Doomsday shift?

Armstrong (SOA post §2.1) argues that there is no Doomsday argument because his history
distinguished him from every other human long before he could validate the setup. In bridge
terms "the history pins down your identity" is `Exclusive K o h`. What is true:

* it does **not** remove the shift under a census over all humans: the history cancels
  (`post_eq_labelPost_of_exclusive`) and the census odds remain (`postOdds_censusBridge`);
* it removes the shift exactly when the reference class is the one the history hands you
  (post §2.6: "the reference class is not something you get to choose: the history `h` will
  give it to you"): the census over the observers who can have `h` is the address bridge, so
  it is SIA (`post_censusBridge_historyClass`) and the odds are the prior odds
  (`postOdds_censusBridge_historyClass`);
* under a mixture of the two, the factor is strictly between `1` and the census factor
  (`labelOdds_censusAddressMix`), and no history can move the mixture weights
  (`post_mix_of_exclusive`). So "SOA has no Doomsday" needs the extra assumption that census
  bridges over all humans have negligible weight in `P_L`. -/

/-- **A census over all humans keeps the Doomsday shift, however detailed the history.** -/
theorem postOdds_censusBridge [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    [DecidableEq O] (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O) (K : O → H → ℝ≥0∞)
    {o : O} {h : H} (hx : Exclusive K o h) {w₁ w₂ : W} (h₁ : o ∈ R w₁) (h₂ : o ∈ R w₂)
    (hμ : μ {w₁} ≠ 0) :
    postOdds μ (censusBridge R) K h w₁ w₂ = priorOdds μ w₁ w₂ * ((R w₂).card / (R w₁).card) := by
  rw [postOdds, post_eq_labelPost_of_exclusive μ _ K o h hx,
    post_eq_labelPost_of_exclusive μ _ K o h hx, ← labelOdds, labelOdds_censusBridge μ R o h₁ h₂ hμ]

/-- The epistemic reference class of the history `h`: the members of `R w` who can have `h`. -/
noncomputable def historyClass [DecidableEq O] (R : W → Finset O) (K : O → H → ℝ≥0∞) (h : H)
    (w : W) : Finset O :=
  (R w).filter fun o => K o h ≠ 0

/-- For a history only `o` can have, the census over its epistemic reference class gives `o`
the fixed address weight `1`. -/
theorem censusBridge_historyClass_sel [DecidableEq O] (R : W → Finset O) (K : O → H → ℝ≥0∞)
    {o : O} {h : H} (hx : Exclusive K o h) (w : W) :
    (censusBridge (historyClass R K h)).sel w o =
      (addressBridge (fun w o => o ∈ R w) 1).sel w o := by
  by_cases hw : o ∈ R w
  · have hc : historyClass R K h w = {o} := by
      ext o'
      simp only [historyClass, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hk⟩
        by_contra hne
        exact hk (hx.1 o' hne)
      · rintro rfl
        exact ⟨hw, hx.2.1⟩
    simp [censusBridge, addressBridge, hc, hw]
  · have : o ∉ historyClass R K h w := by simp [historyClass, hw]
    simp [censusBridge, addressBridge, this, hw]

/-- **The census over the observers who share your history is SIA.** -/
theorem post_censusBridge_historyClass [MeasurableSpace W] [Fintype O] [DecidableEq O]
    (μ : Measure W) (R : W → Finset O) (K : O → H → ℝ≥0∞) {o : O} {h : H} (hx : Exclusive K o h)
    (hm : MeasurableSet {w | o ∈ R w}) (E : Set W) (hE : MeasurableSet E) :
    post μ (censusBridge (historyClass R K h)) K h E = siaPost μ (fun w o => o ∈ R w) o E := by
  rw [post_eq_labelPost_of_exclusive μ _ K o h hx,
    labelPost_congr_sel μ o (censusBridge_historyClass_sel R K hx),
    labelPost_addressBridge μ _ 1 one_ne_zero ENNReal.one_ne_top o hm E hE]

/-- **No Doomsday shift with the reference class the history gives you.** -/
theorem postOdds_censusBridge_historyClass [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype O] [DecidableEq O] (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O)
    (K : O → H → ℝ≥0∞) {o : O} {h : H} (hx : Exclusive K o h) {w₁ w₂ : W} (h₁ : o ∈ R w₁)
    (h₂ : o ∈ R w₂) (hμ : μ {w₁} ≠ 0) :
    postOdds μ (censusBridge (historyClass R K h)) K h w₁ w₂ = priorOdds μ w₁ w₂ := by
  rw [postOdds, post_eq_labelPost_of_exclusive μ _ K o h hx,
    post_eq_labelPost_of_exclusive μ _ K o h hx, ← labelOdds, labelOdds,
    labelPost_congr_sel μ o (censusBridge_historyClass_sel R K hx), ← labelOdds]
  exact labelOdds_addressBridge μ _ one_ne_zero ENNReal.one_ne_top o h₁ h₂ hμ

/-- The two-bridge mixture: census over `R` with program weight `a`, fixed address (weight `1`
on members of `R`) with program weight `c`. -/
noncomputable def censusAddressMix [DecidableEq O] (a c : ℝ≥0∞) (R : W → Finset O) :
    Bridge W O :=
  mix (fun i : Bool => bif i then a else c)
    (fun i => bif i then censusBridge R else addressBridge (fun w o => o ∈ R w) 1)

theorem censusAddressMix_sel_of_mem [DecidableEq O] (a c : ℝ≥0∞) (R : W → Finset O) {w : W}
    {o : O} (h : o ∈ R w) :
    (censusAddressMix a c R).sel w o = a * ((R w).card : ℝ≥0∞)⁻¹ + c := by
  simp [censusAddressMix, mix, censusBridge, addressBridge, h]

/-- **The mixture interpolates.** Under `a · census + c · address`, the posterior odds are the
prior odds times `(a/|R w₁| + c) / (a/|R w₂| + c)`: the census factor `|R w₂|/|R w₁|` at `c = 0`,
no shift at `a = 0`. -/
theorem labelOdds_censusAddressMix [MeasurableSpace W] [MeasurableSingletonClass W]
    [DecidableEq O] (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O) {a c : ℝ≥0∞}
    (ha : a ≠ ∞) (hc : c ≠ ∞) (hac : a ≠ 0 ∨ c ≠ 0) (o : O) {w₁ w₂ : W} (h₁ : o ∈ R w₁)
    (h₂ : o ∈ R w₂) (hμ : μ {w₁} ≠ 0) :
    labelOdds μ (censusAddressMix a c R) o w₁ w₂ =
      priorOdds μ w₁ w₂ *
        ((a * ((R w₁).card : ℝ≥0∞)⁻¹ + c) / (a * ((R w₂).card : ℝ≥0∞)⁻¹ + c)) := by
  have hne : ∀ {w}, o ∈ R w → a * ((R w).card : ℝ≥0∞)⁻¹ + c ≠ 0 := by
    intro w hw
    rcases hac with ha0 | hc0
    · exact fun h0 => mul_ne_zero ha0 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
        (le_antisymm (h0 ▸ le_self_add) zero_le)
    · exact fun h0 => hc0 (le_antisymm (h0 ▸ le_add_self) zero_le)
  have hnt : ∀ {w}, o ∈ R w → a * ((R w).card : ℝ≥0∞)⁻¹ + c ≠ ∞ := by
    intro w hw
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ha (ENNReal.inv_ne_top.2 ?_), hc⟩
    exact_mod_cast (Finset.card_pos.2 ⟨o, hw⟩).ne'
  have hle : ∀ w, (censusAddressMix a c R).sel w o ≤ a + c := by
    intro w
    simp only [censusAddressMix, mix, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    gcongr
    · exact (mul_le_mul_right (censusBridge_sel_le_one R w o) a).trans (mul_one a).le
    · simp only [addressBridge]; split_ifs <;> simp
  have hZ : ∫⁻ w, (censusAddressMix a c R).sel w o ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ha, hc⟩)
      (measure_ne_top μ Set.univ)) ?_
    calc ∫⁻ w, (censusAddressMix a c R).sel w o ∂μ ≤ ∫⁻ _, a + c ∂μ := lintegral_mono hle
      _ = (a + c) * μ Set.univ := lintegral_const _
  rw [labelOdds_eq μ _ o w₁ w₂ (lintegral_sel_ne_zero μ _ o w₁
      (by rw [censusAddressMix_sel_of_mem a c R h₁]; exact hne h₁) hμ) hZ,
    censusAddressMix_sel_of_mem a c R h₁, censusAddressMix_sel_of_mem a c R h₂,
    mul_div_mul_eq_div_mul_div _ _ _ _ (hne h₂) (hnt h₂), priorOdds]

/-! ## 2. The Presumptuous Philosopher (*Anthropic Bias*, ch. 7)

Theories `T₁`, `T₂` are worlds with populations `R w`. Nothing the observers have seen tells
them apart: the history `h` so far is one that every observer can have with the same weight
(`∀ o, K o h = k`). This is Bostrom's setting, "I am an observer" and nothing else. -/

theorem joint_univ_ne_zero [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H) {w : W}
    (hs : ∑ o, b.sel w o * K o h ≠ 0) (hμ : μ {w} ≠ 0) : joint μ b K h Set.univ ≠ 0 := by
  rw [joint, Measure.restrict_univ]
  refine (lt_of_lt_of_le ?_ (setLIntegral_le_lintegral {w} _)).ne'
  rw [lintegral_singleton]
  exact pos_iff_ne_zero.2 (mul_ne_zero hs hμ)

theorem joint_univ_ne_top [MeasurableSpace W] [Fintype O] (μ : Measure W) [IsFiniteMeasure μ]
    (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ w, ∑ o, b.sel w o * K o h ≤ C) : joint μ b K h Set.univ ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (measure_ne_top μ Set.univ)) ?_
  rw [joint, Measure.restrict_univ, ← lintegral_const]
  exact lintegral_mono hle

theorem sum_addressBridge_mul_shared [Fintype O] [DecidableEq O] (R : W → Finset O)
    (K : O → H → ℝ≥0∞) {h : H} {k : ℝ≥0∞} (hk : ∀ o, K o h = k) (w : W) :
    ∑ o, (addressBridge (fun w o => o ∈ R w) 1).sel w o * K o h = (R w).card * k := by
  simp only [addressBridge, hk, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem sum_censusBridge_mul_shared [Fintype O] [DecidableEq O] (R : W → Finset O)
    (K : O → H → ℝ≥0∞) {h : H} {k : ℝ≥0∞} (hk : ∀ o, K o h = k) {w : W} (hne : (R w).Nonempty) :
    ∑ o, (censusBridge R).sel w o * K o h = k := by
  simp only [hk]
  rw [← Finset.sum_mul, sum_censusBridge_sel R w hne, one_mul]

/-- **The Presumptuous Philosopher (SIA).** With a shared history, the address bridge multiplies
the prior odds of `w₁` against `w₂` by `|R w₁| / |R w₂|`: a theory with a trillion times more
observers gains a factor of a trillion. -/
theorem presumptuous_address [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    [DecidableEq O] (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O) (K : O → H → ℝ≥0∞)
    {h : H} {k : ℝ≥0∞} (hk : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞) {w₁ w₂ : W}
    (hne₁ : (R w₁).Nonempty) (hne₂ : (R w₂).Nonempty) (hμ : μ {w₁} ≠ 0) :
    postOdds μ (addressBridge (fun w o => o ∈ R w) 1) K h w₁ w₂ =
      priorOdds μ w₁ w₂ * ((R w₁).card / (R w₂).card) := by
  have hc : ∀ {w}, (R w).Nonempty → ((R w).card : ℝ≥0∞) ≠ 0 := fun hn => by
    exact_mod_cast (Finset.card_pos.2 hn).ne'
  have hZ0 : joint μ (addressBridge (fun w o => o ∈ R w) 1) K h Set.univ ≠ 0 := by
    refine joint_univ_ne_zero μ _ K h ?_ hμ
    rw [sum_addressBridge_mul_shared R K hk]
    exact mul_ne_zero (hc hne₁) hk0
  have hZ : joint μ (addressBridge (fun w o => o ∈ R w) 1) K h Set.univ ≠ ∞ := by
    refine joint_univ_ne_top μ _ K h (C := Fintype.card O * k)
      (ENNReal.mul_ne_top (by simp) hkt) fun w => ?_
    rw [sum_addressBridge_mul_shared R K hk]
    gcongr
    exact_mod_cast Finset.card_le_univ _
  rw [postOdds_eq μ _ K h w₁ w₂ hZ0 hZ,
    sum_addressBridge_mul_shared R K hk, sum_addressBridge_mul_shared R K hk,
    mul_div_mul_eq_div_mul_div _ _ _ _ (mul_ne_zero (hc hne₂) hk0)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hkt),
    ENNReal.mul_div_mul_right _ _ hk0 hkt, priorOdds]

/-- **SSA is indifferent to population size.** With a shared history, the census bridge
returns the prior odds between any two worlds with nonempty reference classes. -/
theorem presumptuous_census [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    [DecidableEq O] (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O) (K : O → H → ℝ≥0∞)
    {h : H} {k : ℝ≥0∞} (hk : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞) {w₁ w₂ : W}
    (hne₁ : (R w₁).Nonempty) (hne₂ : (R w₂).Nonempty) (hμ : μ {w₁} ≠ 0) :
    postOdds μ (censusBridge R) K h w₁ w₂ = priorOdds μ w₁ w₂ := by
  have hZ0 : joint μ (censusBridge R) K h Set.univ ≠ 0 := by
    refine joint_univ_ne_zero μ _ K h ?_ hμ
    rw [sum_censusBridge_mul_shared R K hk hne₁]
    exact hk0
  have hZ : joint μ (censusBridge R) K h Set.univ ≠ ∞ := by
    refine joint_univ_ne_top μ _ K h (C := Fintype.card O * k)
      (ENNReal.mul_ne_top (by simp) hkt) fun w => ?_
    refine (Finset.sum_le_sum fun o _ => mul_le_mul_left
      (censusBridge_sel_le_one R w o) _).trans ?_
    simp [hk]
  rw [postOdds_eq μ _ K h w₁ w₂ hZ0 hZ,
    sum_censusBridge_mul_shared R K hk hne₁, sum_censusBridge_mul_shared R K hk hne₂, priorOdds]
  exact ENNReal.mul_div_mul_left _ _ hk0 hkt

theorem sum_censusAddressMix_mul_shared [Fintype O] [DecidableEq O] (a c : ℝ≥0∞)
    (R : W → Finset O) (K : O → H → ℝ≥0∞) {h : H} {k : ℝ≥0∞} (hk : ∀ o, K o h = k) {w : W}
    (hne : (R w).Nonempty) :
    ∑ o, (censusAddressMix a c R).sel w o * K o h = (a + c * (R w).card) * k := by
  have e : ∀ o, (censusAddressMix a c R).sel w o * K o h =
      a * ((censusBridge R).sel w o * K o h) +
        c * ((addressBridge (fun w o => o ∈ R w) 1).sel w o * K o h) := by
    intro o
    simp only [censusAddressMix, mix, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_censusBridge_mul_shared R K hk hne, sum_addressBridge_mul_shared R K hk]
  ring

/-- **The mixture is presumptuous unless the address bridge is very expensive.** Under
`a · census + c · address` with a shared history, the prior odds are multiplied by
`(a + c |R w₁|) / (a + c |R w₂|)`. For `|R w₂| = 10¹²·|R w₁|` this is near `10⁻¹²` as soon as
`c |R w₁|` dominates `a`; indifference needs `c ≪ a / |R w₂|`. -/
theorem presumptuous_censusAddressMix [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype O] [DecidableEq O] (μ : Measure W) [IsFiniteMeasure μ] (R : W → Finset O)
    (K : O → H → ℝ≥0∞) {h : H} {k : ℝ≥0∞} (hk : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    {a c : ℝ≥0∞} (ha : a ≠ ∞) (hc : c ≠ ∞) (hac : a ≠ 0 ∨ c ≠ 0) {w₁ w₂ : W}
    (hne₁ : (R w₁).Nonempty) (hne₂ : (R w₂).Nonempty) (hμ : μ {w₁} ≠ 0) :
    postOdds μ (censusAddressMix a c R) K h w₁ w₂ =
      priorOdds μ w₁ w₂ * ((a + c * (R w₁).card) / (a + c * (R w₂).card)) := by
  have hne : ∀ {w}, (R w).Nonempty → a + c * (R w).card ≠ 0 := by
    intro w hn h0
    rcases hac with ha0 | hc0
    · exact ha0 (le_antisymm (h0 ▸ le_self_add) zero_le)
    · exact mul_ne_zero hc0 (by exact_mod_cast (Finset.card_pos.2 hn).ne')
        (le_antisymm (h0 ▸ le_add_self) zero_le)
  have hnt : ∀ {w}, a + c * ((R w).card : ℝ≥0∞) ≠ ∞ := fun {_} =>
    ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top hc (ENNReal.natCast_ne_top _)⟩
  have hZ0 : joint μ (censusAddressMix a c R) K h Set.univ ≠ 0 := by
    refine joint_univ_ne_zero μ _ K h ?_ hμ
    rw [sum_censusAddressMix_mul_shared a c R K hk hne₁]
    exact mul_ne_zero (hne hne₁) hk0
  have hZ : joint μ (censusAddressMix a c R) K h Set.univ ≠ ∞ := by
    refine joint_univ_ne_top μ _ K h (C := (a + c * Fintype.card O) * k)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top hc (by simp)⟩) hkt)
      fun w => ?_
    by_cases hn : (R w).Nonempty
    · rw [sum_censusAddressMix_mul_shared a c R K hk hn]
      gcongr
      exact_mod_cast Finset.card_le_univ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      simp [censusAddressMix, mix, censusBridge, addressBridge, hn]
  rw [postOdds_eq μ _ K h w₁ w₂ hZ0 hZ,
    sum_censusAddressMix_mul_shared a c R K hk hne₁,
    sum_censusAddressMix_mul_shared a c R K hk hne₂,
    mul_div_mul_eq_div_mul_div _ _ _ _ (mul_ne_zero (hne hne₂) hk0) (ENNReal.mul_ne_top hnt hkt),
    ENNReal.mul_div_mul_right _ _ hk0 hkt, priorOdds]

/-- **The philosopher's factor is a free copy index** (`SOA.Multiverse`). If `T₂` is `T₁` copied
`n` times, the address bridge on the copied population is `freeCopiedBridge n` of the address
bridge on one copy, so it multiplies every `P_L`-weight by `n` (`joint_freeCopiedBridge`). The
census over all copies is `copiedCensus n R`, which agrees with one copy for every event
(`joint_copiedCensus`): SSA does not see the copies. -/
theorem joint_addressBridge_copies [MeasurableSpace W] [Fintype O] [DecidableEq O]
    (μ : Measure W) (n : ℕ) (R : W → Finset O) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    joint μ (addressBridge (fun w (io : Fin n × O) => io.2 ∈ R w) 1)
        (Multiverse.copyKernel n K) h E =
      n * joint μ (addressBridge (fun w o => o ∈ R w) 1) K h E := by
  have e : addressBridge (fun w (io : Fin n × O) => io.2 ∈ R w) 1 =
      Multiverse.freeCopiedBridge n (addressBridge (fun w o => o ∈ R w) 1) := by
    simp only [addressBridge, Multiverse.freeCopiedBridge]
  rw [e]
  exact Multiverse.joint_freeCopiedBridge μ n _ K h E

/-! ## 3. Adam & Eve, Lazy Adam, UN++ (*Anthropic Bias*, ch. 9)

A past event (a wounded deer passes, `true`) has prior `μ`. Adam and Eve form the firm intention
to have a child unless it happens; a child brings `M` further humans. So the total population
is `2` if the deer came and `2 + M` otherwise, and Adam has birth rank `0`. The plan is a
*future* action; the deer is in the *past* of every observer. -/

/-- Total population under Lazy Adam's plan with `M` descendants. -/
def lazyAdamN (M : ℕ) (w : Bool) : ℕ := bif w then 2 else 2 + M

/-- On two worlds, the label posterior on `true` is `sel true · μ{true} / Σ`. -/
theorem labelPost_bool_true (μ : Measure Bool) (b : Bridge Bool O) (o : O) :
    labelPost μ b o {true} =
      b.sel true o * μ {true} / (b.sel true o * μ {true} + b.sel false o * μ {false}) := by
  rw [labelPost, lintegral_singleton, lintegral_fintype, Fintype.sum_bool]

/-- **Lazy Adam under SSA.** The census raises the odds of the deer by the factor `(2 + M)/2`.
With no plan (`M = 0`) the odds are the prior odds. -/
theorem lazyAdam_census (μ : Measure Bool) [IsFiniteMeasure μ] (M : ℕ) (hμ : μ {true} ≠ 0) :
    labelOdds μ (censusBridge (humans (lazyAdamN M))) 0 true false =
      priorOdds μ true false * ((2 + M : ℕ) / 2) := by
  rw [doomsday_census μ _ 0 (by simp [lazyAdamN]) (by simp [lazyAdamN]) hμ]
  simp [lazyAdamN]

/-- **The future plan moves the probability of the past event (SSA).** Forming the intention
(`M ≠ 0`) makes the census odds of the deer strictly larger than without it (`M = 0`), where
they are the prior odds. -/
theorem lazyAdam_census_plan_dependent (μ : Measure Bool) [IsFiniteMeasure μ] {M : ℕ}
    (hM : M ≠ 0) (hμt : μ {true} ≠ 0) (hμf : μ {false} ≠ 0) :
    labelOdds μ (censusBridge (humans (lazyAdamN 0))) 0 true false = priorOdds μ true false ∧
      priorOdds μ true false < labelOdds μ (censusBridge (humans (lazyAdamN M))) 0 true false := by
  refine ⟨?_, priorOdds_lt_doomsday_census μ _ 0 (by simp [lazyAdamN])
    (by simp [lazyAdamN]; omega) hμt hμf⟩
  rw [lazyAdam_census μ 0 hμt]
  simp [ENNReal.div_self]

/-- **Lazy Adam's psychokinesis (SSA).** For any prior that gives the deer positive probability,
the census posterior that the deer came tends to `1` as the number of intended descendants
grows. -/
theorem tendsto_lazyAdam_census (μ : Measure Bool) [IsFiniteMeasure μ] (hμ : μ {true} ≠ 0) :
    Filter.Tendsto (fun M => labelPost μ (censusBridge (humans (lazyAdamN M))) 0 {true})
      Filter.atTop (nhds 1) := by
  set a : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ * μ {true}
  have ha0 : a ≠ 0 := mul_ne_zero (by simp) hμ
  have hat : a ≠ ∞ := ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)
  have e : ∀ M, labelPost μ (censusBridge (humans (lazyAdamN M))) 0 {true} =
      a / (a + ((2 + M : ℕ) : ℝ≥0∞)⁻¹ * μ {false}) := by
    intro M
    rw [labelPost_bool_true, censusBridge_sel_of_mem _ (by simp [humans, lazyAdamN]),
      censusBridge_sel_of_mem _ (by simp [humans, lazyAdamN])]
    simp [humans, lazyAdamN, a]
  simp_rw [e]
  have hx : Filter.Tendsto (fun M : ℕ => ((2 + M : ℕ) : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (Filter.tendsto_atTop_mono (fun k => Nat.le_add_left k 2) Filter.tendsto_id)
  have hden : Filter.Tendsto (fun M : ℕ => a + ((2 + M : ℕ) : ℝ≥0∞)⁻¹ * μ {false}) Filter.atTop
      (nhds a) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const hx (Or.inr (measure_ne_top μ _)))
  simpa [ENNReal.div_self ha0 hat] using
    ENNReal.Tendsto.div tendsto_const_nhds (Or.inl ha0) hden (Or.inl hat)

/-- **No psychokinesis (SIA).** Under the address bridge, Adam's posterior on the deer is the
prior, whatever the plan. -/
theorem lazyAdam_address (μ : Measure Bool) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (M : ℕ) :
    labelPost μ (addressBridge (rankAlive (lazyAdamN M)) c) 0 {true} = μ {true} / μ Set.univ :=
  doomsday_address_eq_prior μ _ hc0 hc 0 (fun w => by cases w <;> simp [lazyAdamN]) _
    (measurableSet_singleton _)

/-! ### UN++

`n` gamma ray bursts, each with prior probability `9/10`, independently; for each burst that
happens UN++ multiplies the total number of humans by `m`. Worlds are burst patterns
`w : Fin n → Bool`, the population is `N₀ · m ^ (number of bursts)`, and the observer is any
fixed human who exists in every world, say rank `0`. -/

/-- Number of bursts in the pattern `w`. -/
def bursts {n : ℕ} (w : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => w i = true).card

/-- Population under UN++'s resolution. -/
def unppN (n N₀ m : ℕ) (w : Fin n → Bool) : ℕ := N₀ * m ^ bursts w

/-- The pattern with no bursts. -/
def noBursts (n : ℕ) : Fin n → Bool := fun _ => false

/-- Independent bursts, each with probability `9/10`. -/
noncomputable def burstPrior (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => boolPrior (9 / 10) (1 / 10)

instance : IsFiniteMeasure (boolPrior (9 / 10) (1 / 10)) :=
  isFiniteMeasure_boolPrior (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.div_ne_top (by simp) (by simp))

/-- **UN++ under SSA, odds form.** For any prior, the census divides the odds of a pattern with
`k` bursts against no bursts by `m ^ k`. -/
theorem unpp_census_odds {n : ℕ} (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] {N₀ m : ℕ}
    (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) (w : Fin n → Bool) (hμ : μ {w} ≠ 0) :
    labelOdds μ (censusBridge (humans (unppN n N₀ m))) 0 w (noBursts n) =
      priorOdds μ w (noBursts n) / (m : ℝ≥0∞) ^ bursts w := by
  have hb : bursts (noBursts n) = 0 := by simp [bursts, noBursts]
  have hpos : ∀ v, 0 < unppN n N₀ m v := fun v =>
    Nat.mul_pos (Nat.pos_of_ne_zero hN₀) (pow_pos (Nat.pos_of_ne_zero hm) _)
  rw [doomsday_census μ _ 0 (hpos w) (hpos _) hμ]
  simp only [unppN, hb, pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
  have hN : (N₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN₀
  rw [div_eq_mul_inv (priorOdds μ w (noBursts n)), div_eq_mul_inv (N₀ : ℝ≥0∞),
    ENNReal.mul_inv (Or.inl hN) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc (N₀ : ℝ≥0∞),
    ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _), one_mul]

theorem inv_unppN {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (w : Fin n → Bool) :
    ((unppN n N₀ m w : ℕ) : ℝ≥0∞)⁻¹ =
      (N₀ : ℝ≥0∞)⁻¹ * ∏ i, (bif w i then (m : ℝ≥0∞)⁻¹ else 1) := by
  have hN : (N₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN₀
  have hp : ∏ i, (bif w i then (m : ℝ≥0∞)⁻¹ else 1) = ((m : ℝ≥0∞) ^ bursts w)⁻¹ := by
    rw [ENNReal.inv_pow, bursts, ← Finset.prod_const]
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by cases w i <;> rfl
  rw [hp, unppN, Nat.cast_mul, Nat.cast_pow,
    ENNReal.mul_inv (Or.inl hN) (Or.inl (ENNReal.natCast_ne_top _))]

/-- **UN++ under SSA, Bostrom's claim.** With independent `90%` bursts, the census posterior
that no burst happens is `(1 + 9/m)^{-n}`, which tends to `1` as `m → ∞` for fixed `n`
("UN++ can then be confident that the gamma ray bursts will not happen, provided `m` is
sufficiently great compared to `n`"). The prior probability is `(1/10)^n`. -/
theorem unpp_census {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) :
    labelPost (burstPrior n) (censusBridge (humans (unppN n N₀ m))) 0 {noBursts n} =
      ((1 + 9 * (m : ℝ≥0∞)⁻¹)⁻¹) ^ n := by
  have hmem : ∀ w, 0 ∈ humans (unppN n N₀ m) w := fun w => by
    simp only [humans, unppN, Finset.mem_range]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hN₀) (pow_pos (Nat.pos_of_ne_zero hm) _)
  have hsel : ∀ w, (censusBridge (humans (unppN n N₀ m))).sel w 0 =
      (N₀ : ℝ≥0∞)⁻¹ * ∏ i, (bif w i then (m : ℝ≥0∞)⁻¹ else 1) := fun w => by
    rw [censusBridge_sel_of_mem _ (hmem w), humans, Finset.card_range, inv_unppN hN₀]
  have hμ : ∀ w, burstPrior n {w} = ∏ i, (bif w i then (9 / 10 : ℝ≥0∞) else 1 / 10) := fun w => by
    rw [burstPrior, Measure.pi_singleton]
    exact Finset.prod_congr rfl fun i _ => by cases w i <;> simp
  have hden : ∫⁻ w, (censusBridge (humans (unppN n N₀ m))).sel w 0 ∂(burstPrior n) =
      (N₀ : ℝ≥0∞)⁻¹ * (9 / 10 * (m : ℝ≥0∞)⁻¹ + 1 / 10) ^ n := by
    rw [lintegral_fintype]
    simp_rw [hsel, hμ, mul_assoc, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
      (bif b then (m : ℝ≥0∞)⁻¹ else 1) * bif b then (9 / 10 : ℝ≥0∞) else 1 / 10)]
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_comm]
  have hnum : ∫⁻ w in {noBursts n}, (censusBridge (humans (unppN n N₀ m))).sel w 0
      ∂(burstPrior n) = (N₀ : ℝ≥0∞)⁻¹ * (1 / 10) ^ n := by
    rw [lintegral_singleton, hsel, hμ]
    simp [noBursts]
  have hN : (N₀ : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hNt : (N₀ : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN₀)
  have hten : (1 / 10 : ℝ≥0∞) ≠ 0 := by simp
  have htent : (1 / 10 : ℝ≥0∞) ≠ ∞ := by simp
  rw [labelPost, hnum, hden, ENNReal.mul_div_mul_left _ _ hN hNt,
    show (9 / 10 * (m : ℝ≥0∞)⁻¹ + 1 / 10) = (1 + 9 * (m : ℝ≥0∞)⁻¹) * (1 / 10) by
      simp only [div_eq_mul_inv]; ring, mul_pow]
  nth_rw 1 [← one_mul ((1 / 10 : ℝ≥0∞) ^ n)]
  rw [ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hten) (ENNReal.pow_ne_top htent), one_div,
    ENNReal.inv_pow]

/-- **UN++ under SIA.** The address bridge returns the prior `(1/10)^n` for "no bursts",
whatever UN++ resolves. -/
theorem unpp_address {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) :
    labelPost (burstPrior n) (addressBridge (rankAlive (unppN n N₀ m)) 1) 0 {noBursts n} =
      (1 / 10 : ℝ≥0∞) ^ n := by
  rw [doomsday_address_eq_prior _ _ one_ne_zero ENNReal.one_ne_top 0 (fun w => by
      simp only [unppN]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hN₀) (pow_pos (Nat.pos_of_ne_zero hm) _))
    _ (measurableSet_singleton _), burstPrior, Measure.pi_singleton, Measure.pi_univ]
  have h1 : (9 / 10 : ℝ≥0∞) + 1 / 10 = 1 := by
    rw [ENNReal.div_add_div_same, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  simp only [noBursts, boolPrior_false, boolPrior_univ, h1, Finset.prod_const_one, div_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For fixed `n`, the census posterior of "no bursts" tends to `1` as `m → ∞`. -/
theorem tendsto_unpp_census (n : ℕ) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) :
    Filter.Tendsto (fun m : ℕ =>
        labelPost (burstPrior n) (censusBridge (humans (unppN n N₀ (m + 1)))) 0 {noBursts n})
      Filter.atTop (nhds 1) := by
  simp_rw [unpp_census hN₀ (Nat.succ_ne_zero _)]
  have hx : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ≥0∞))⁻¹) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have h1 : Filter.Tendsto (fun m : ℕ => 1 + 9 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹) Filter.atTop
      (nhds 1) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hx (Or.inr (by simp)))
  have h3 : Filter.Tendsto (fun m : ℕ => (1 + 9 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹) Filter.atTop
      (nhds 1) := by simpa using tendsto_inv_iff.2 h1
  have h4 := ((ENNReal.continuous_pow n).tendsto 1).comp h3
  rw [one_pow] at h4
  exact h4

/-! ## Instances and negative tests -/

/-- The census and address verdicts really differ on Bostrom's numbers: `1000/19` against the
prior odds `1/19`. -/
theorem doomsday_bostrom_census_ne_address :
    labelOdds bostromPrior (censusBridge (humans bostromN)) (60 * 10 ^ 9) true false ≠
      labelOdds bostromPrior (addressBridge (rankAlive bostromN) 1) (60 * 10 ^ 9) true false := by
  rw [doomsday_bostrom, doomsday_address bostromPrior bostromN one_ne_zero ENNReal.one_ne_top _
      (by decide) (by decide) (by simp [bostromPrior])]
  have hp : priorOdds bostromPrior true false = 1 / 19 := by
    rw [priorOdds, bostromPrior, boolPrior_true, boolPrior_false, div_eq_mul_inv (19 : ℝ≥0∞)]
    nth_rw 1 [← one_mul (20⁻¹ : ℝ≥0∞)]
    exact ENNReal.mul_div_mul_right _ _ (by simp) (by simp)
  rw [hp]
  intro h
  have := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_div] at this

/-- A history only the human of rank `0` can have (here with three humans in all), so the
hypothesis `Exclusive` of `postOdds_censusBridge` and `postOdds_censusBridge_historyClass` is
satisfiable. -/
theorem exclusive_rankZero :
    Exclusive (fun (o : Fin 3) (_ : Unit) => if o = 0 then (1 : ℝ≥0∞) else 0) 0 () :=
  ⟨fun o ho => by simp [ho], by simp, by simp⟩

/-- Non-vacuity of the Presumptuous Philosopher hypotheses: theory `true` has one observer,
theory `false` three, all with the same history; the address bridge gives odds `1/3` times the
prior odds. -/
example :
    postOdds (boolPrior 2⁻¹ 2⁻¹) (addressBridge (fun w (o : Fin 3) =>
        o ∈ (bif w then ({0} : Finset (Fin 3)) else Finset.univ)) 1)
      (fun _ (_ : Unit) => 1) () true false =
      priorOdds (boolPrior 2⁻¹ 2⁻¹) true false * (1 / 3) := by
  have := isFiniteMeasure_boolPrior (p := 2⁻¹) (q := 2⁻¹) (by simp) (by simp)
  rw [presumptuous_address (boolPrior 2⁻¹ 2⁻¹)
    (fun w => bif w then ({0} : Finset (Fin 3)) else Finset.univ)
    (fun (_ : Fin 3) (_ : Unit) => (1 : ℝ≥0∞)) (h := ()) (k := 1)
    (fun _ => rfl) one_ne_zero ENNReal.one_ne_top (by simp) (by simp) (by simp)]
  simp

end SOA.Bostrom
