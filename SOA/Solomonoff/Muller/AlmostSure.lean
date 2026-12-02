import SOA.Solomonoff.Convergence

set_option autoImplicit false

/-!
# Almost-sure convergence of dominating predictors

`SOA.Solomonoff.Convergence` bounds the summed *expected* squared prediction error of a
semimeasure `ν` that dominates a measure `μ`. This file turns that into the almost-sure
statement that Müller (*Law without law*, Quantum 4, 301 (2020), Lemma 4.3) quotes from
Li–Vitányi (Corollary 5.2.1 in his reference [47]; not checked here beyond his statement of it).

Let `P` be a probability measure on infinite bit sequences and `μ = prefixMass P` its cylinder
function. If a bit semimeasure `ν` satisfies `c * μ x ≤ ν x` for all `x` and some `c > 0`, then
for `P`-almost every sequence `z`:

* `ν(b | z₁…zₙ) - μ(b | z₁…zₙ) → 0` for both bits `b` (`ae_tendsto_condBit_sub`);
* `ν(0 | z₁…zₙ) + ν(1 | z₁…zₙ) → 1`, asymptotic normalisation (`ae_tendsto_sum_condBit`);
* the normalised predictions `ν(z₁…zₙ b) / (ν(z₁…zₙ 0) + ν(z₁…zₙ 1))` also converge to `μ`'s
  (`ae_tendsto_normCondBit_sub`).

The proof: by `sum_expectedSqError_le` (and its mirror image for the bit `true`,
`sum_expectedSqErrorBit_le`) the squared errors have summable expectations, so
`∫ ∑ₜ errₜ² dP < ∞`, so the sum is finite almost everywhere, so its terms tend to `0`.

## Main definitions

* `condBit ν x b = ν (x ++ [b]) / ν x`, `normCondBit ν x b`: one-step predictions.
* `expectedSqErrorBit μ ν b t`: the expected squared error in predicting the bit `b`.
* `prefixMass P x`: the `P`-probability that a sequence begins with `x`.
-/

open MeasureTheory Filter Real Topology
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Predictions of either bit -/

/-- The predicted probability that the bit `b` follows `x`. -/
noncomputable def condBit (ν : List Bool → ℝ) (x : List Bool) (b : Bool) : ℝ :=
  ν (x ++ [b]) / ν x

/-- The normalised predicted probability that `b` follows `x`: the one-step prediction of the
Solomonoff normalisation of `ν`. -/
noncomputable def normCondBit (ν : List Bool → ℝ) (x : List Bool) (b : Bool) : ℝ :=
  ν (x ++ [b]) / (ν (x ++ [false]) + ν (x ++ [true]))

/-- The `μ`-expected squared difference of the two predictions of the bit `b` at step `t`. -/
noncomputable def expectedSqErrorBit (μ ν : List Bool → ℝ) (b : Bool) (t : ℕ) : ℝ :=
  ∑ x ∈ words Bool t, μ x * (condBit μ x b - condBit ν x b) ^ 2

variable {μ ν : List Bool → ℝ}

theorem expectedSqErrorBit_false (μ ν : List Bool → ℝ) (t : ℕ) :
    expectedSqErrorBit μ ν false t = expectedSqError μ ν t := rfl

theorem IsBitMeasure.comp_map_not (hμ : IsBitMeasure μ) : IsBitMeasure fun x => μ (x.map not) where
  nonneg _ := hμ.nonneg _
  nil := hμ.nil
  additive x := by
    simp only [List.map_append, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true]
    rw [add_comm]
    exact hμ.additive _

theorem IsBitSemimeasure.comp_map_not (hν : IsBitSemimeasure ν) :
    IsBitSemimeasure fun x => ν (x.map not) where
  nonneg _ := hν.nonneg _
  nil_le := hν.nil_le
  superadditive x := by
    simp only [List.map_append, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true]
    rw [add_comm]
    exact hν.superadditive _

/-- Predicting `true` is predicting `false` after swapping the two bits. -/
theorem expectedSqErrorBit_true (μ ν : List Bool → ℝ) (t : ℕ) :
    expectedSqErrorBit μ ν true t =
      expectedSqError (fun x => μ (x.map not)) (fun x => ν (x.map not)) t := by
  have hinv : ∀ x : List Bool, (x.map not).map not = x := fun x => by
    simp [List.map_map, Function.comp_def]
  refine Finset.sum_nbij' (List.map not) (List.map not) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · exact fun x _ => hinv x
  · exact fun x _ => hinv x
  · intro x _
    simp only [condBit, condFalse, List.map_append, List.map_cons, List.map_nil, Bool.not_false,
      hinv]

/-- **Solomonoff's convergence theorem for either bit**: the summed expected squared errors in
predicting `b` are at most `log (1/c) / 2`. -/
theorem sum_expectedSqErrorBit_le (hμ : IsBitMeasure μ) (hν : IsBitSemimeasure ν) {c : ℝ}
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (b : Bool) (n : ℕ) :
    ∑ t ∈ Finset.range n, expectedSqErrorBit μ ν b t ≤ log (1 / c) / 2 := by
  cases b
  · exact sum_expectedSqError_le hμ hν hc hdom n
  · simp only [expectedSqErrorBit_true]
    exact sum_expectedSqError_le hμ.comp_map_not hν.comp_map_not hc (fun x => hdom _) n

theorem IsBitSemimeasure.append_singleton_le (hν : IsBitSemimeasure ν) (x : List Bool)
    (b : Bool) : ν (x ++ [b]) ≤ ν x := by
  have h := hν.superadditive x
  have h0 := hν.nonneg (x ++ [false])
  have h1 := hν.nonneg (x ++ [true])
  cases b <;> linarith

theorem IsBitSemimeasure.condBit_nonneg (hν : IsBitSemimeasure ν) (x : List Bool) (b : Bool) :
    0 ≤ condBit ν x b :=
  div_nonneg (hν.nonneg _) (hν.nonneg _)

theorem IsBitSemimeasure.condBit_le_one (hν : IsBitSemimeasure ν) (x : List Bool) (b : Bool) :
    condBit ν x b ≤ 1 :=
  div_le_one_of_le₀ (hν.append_singleton_le x b) (hν.nonneg x)

theorem IsBitMeasure.condBit_false_add_true (hμ : IsBitMeasure μ) {x : List Bool}
    (hx : μ x ≠ 0) : condBit μ x false + condBit μ x true = 1 := by
  rw [condBit, condBit, ← add_div, hμ.additive, div_self hx]

theorem normCondBit_eq_div {x : List Bool} (hx : ν x ≠ 0) (b : Bool) :
    normCondBit ν x b = condBit ν x b / (condBit ν x false + condBit ν x true) := by
  rw [normCondBit, condBit, condBit, condBit, ← add_div, div_div_div_cancel_right₀ hx]

/-! ### Probability measures on sequences -/

/-- The probability that a `P`-random sequence begins with `x`. -/
noncomputable def prefixMass (P : Measure Tape) (x : List Bool) : ℝ :=
  P.real {ω | ω.take x.length = x}

theorem measurable_comp_take {β : Type*} [MeasurableSpace β] (G : List Bool → β) (t : ℕ) :
    Measurable fun ω : Tape => G (ω.take t) := fun S _ =>
  measurableSet_take_mem t (G ⁻¹' S)

variable (P : Measure Tape)

/-- An integral of a function of the first `t` bits is a finite sum over words. -/
theorem lintegral_comp_take (t : ℕ) (G : List Bool → ℝ≥0∞) :
    ∫⁻ ω, G (ω.take t) ∂P = ∑ x ∈ words Bool t, G x * P {ω | ω.take t = x} := by
  have h : (fun ω : Tape => G (ω.take t)) = fun ω =>
      ∑ x ∈ words Bool t, Set.indicator {ω : Tape | ω.take t = x} (fun _ => G x) ω := by
    funext ω
    rw [Finset.sum_eq_single (ω.take t)]
    · rw [Set.indicator_of_mem rfl]
    · exact fun x _ hx => Set.indicator_of_notMem (fun h : ω.take t = x => hx h.symm) _
    · exact fun h => absurd (mem_words.2 (ω.length_take t)) h
  rw [h, lintegral_finsetSum _ fun x _ => measurable_const.indicator (measurableSet_take_eq t x)]
  exact Finset.sum_congr rfl fun x _ => lintegral_indicator_const (measurableSet_take_eq t x) _

variable [IsProbabilityMeasure P]

theorem isBitMeasure_prefixMass : IsBitMeasure (prefixMass P) where
  nonneg _ := measureReal_nonneg
  nil := by
    have : {ω : Tape | ω.take ([] : List Bool).length = []} = Set.univ :=
      Set.eq_univ_of_forall fun ω => by simp [Tape.take]
    rw [prefixMass, this, probReal_univ]
  additive x := by
    have hset : ∀ b : Bool, {ω : Tape | ω.take (x ++ [b]).length = x ++ [b]} =
        {ω | ω.take x.length = x ∧ ω x.length = b} := fun b => by
      ext ω
      simp only [List.length_append, List.length_singleton, Tape.take_succ, Set.mem_ofPred_eq,
        List.append_singleton_inj]
    have hunion : {ω : Tape | ω.take x.length = x} =
        {ω | ω.take x.length = x ∧ ω x.length = false} ∪
          {ω | ω.take x.length = x ∧ ω x.length = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, ← and_or_left,
        Bool.eq_false_or_eq_true_self, and_true]
    have hd : Disjoint {ω : Tape | ω.take x.length = x ∧ ω x.length = false}
        {ω | ω.take x.length = x ∧ ω x.length = true} :=
      Set.disjoint_left.2 fun ω h₁ h₂ => by
        have := h₁.2.symm.trans h₂.2
        exact absurd this (by decide)
    have hm : MeasurableSet {ω : Tape | ω.take x.length = x ∧ ω x.length = true} := by
      rw [← hset]
      exact measurableSet_take_eq _ _
    rw [prefixMass, prefixMass, prefixMass, hset, hset, hunion, measureReal_union hd hm]

/-- The integrated squared error at step `t` is the expected squared error of
`SOA.Solomonoff.Convergence`. -/
theorem lintegral_sqError (ν : List Bool → ℝ) (b : Bool) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        ((condBit (prefixMass P) (ω.take t) b - condBit ν (ω.take t) b) ^ 2) ∂P =
      ENNReal.ofReal (expectedSqErrorBit (prefixMass P) ν b t) := by
  rw [lintegral_comp_take P t fun x =>
      ENNReal.ofReal ((condBit (prefixMass P) x b - condBit ν x b) ^ 2),
    expectedSqErrorBit, ENNReal.ofReal_sum_of_nonneg
      (f := fun x => prefixMass P x * (condBit (prefixMass P) x b - condBit ν x b) ^ 2)
      fun x _ => mul_nonneg measureReal_nonneg (sq_nonneg _)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hm : ENNReal.ofReal (prefixMass P x) = P {ω | ω.take t = x} := by
    rw [prefixMass, ofReal_measureReal, mem_words.1 hx]
  rw [ENNReal.ofReal_mul (show 0 ≤ prefixMass P x from measureReal_nonneg), hm, mul_comm]

section Dominated

variable {P} (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c)
  (hdom : ∀ x, c * prefixMass P x ≤ ν x)
include hν hc hdom

/-- **Almost-sure convergence** (the first half of Müller's Lemma 4.3). If the semimeasure `ν`
dominates the probability measure `P` on cylinders, then along `P`-almost every sequence the
`ν`-prediction of each next bit approaches the true `P`-conditional probability. -/
theorem ae_tendsto_condBit_sub (b : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n => condBit ν (ω.take n) b - condBit (prefixMass P) (ω.take n) b)
      atTop (𝓝 0) := by
  set F : ℕ → Tape → ℝ≥0∞ := fun t ω =>
    ENNReal.ofReal ((condBit (prefixMass P) (ω.take t) b - condBit ν (ω.take t) b) ^ 2) with hF
  have hmeas : ∀ t, Measurable (F t) := fun t =>
    measurable_comp_take
      (fun x => ENNReal.ofReal ((condBit (prefixMass P) x b - condBit ν x b) ^ 2)) t
  have hnn : ∀ t, 0 ≤ expectedSqErrorBit (prefixMass P) ν b t := fun t =>
    Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hint : ∫⁻ ω, ∑' t, F t ω ∂P ≤ ENNReal.ofReal (log (1 / c) / 2) := by
    rw [lintegral_tsum fun t => (hmeas t).aemeasurable]
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    simp only [hF, lintegral_sqError]
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hnn t]
    exact ENNReal.ofReal_le_ofReal
      (sum_expectedSqErrorBit_le (isBitMeasure_prefixMass P) hν hc hdom b n)
  have hsum : Measurable fun ω => ∑' t, F t ω := by
    simp only [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun n => Finset.measurable_fun_sum _ fun t _ => hmeas t
  have hae := ae_lt_top' hsum.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hint)
  filter_upwards [hae] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun t =>
      (condBit (prefixMass P) (ω.take t) b - condBit ν (ω.take t) b) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa only [hF, Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_zero] using this
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  simpa only [Function.comp_def, abs_sub_comm] using h2

omit hν hc hdom in
/-- Almost every sequence has only prefixes of positive probability. -/
theorem ae_forall_prefixMass_pos (P : Measure Tape) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ∀ n, 0 < prefixMass P (ω.take n) := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ x ∈ {x : List Bool | P {ω | ω.take n = x} = 0},
    {ω | ω.take n = x}) (fun ω hω => ?_)
    ((measure_biUnion_null_iff (Set.to_countable _)).2 fun x hx => hx)
  simp only [Set.mem_ofPred_eq, not_lt] at hω
  have h0 : prefixMass P (ω.take n) = 0 := le_antisymm hω measureReal_nonneg
  rw [prefixMass, ω.length_take, measureReal_eq_zero_iff] at h0
  exact Set.mem_biUnion (x := ω.take n) h0 rfl

/-- **Asymptotic normalisation** (the second half of Müller's Lemma 4.3): along almost every
sequence a dominating semimeasure loses asymptotically no mass in its one-step predictions. -/
theorem ae_tendsto_sum_condBit :
    ∀ᵐ ω ∂P, Tendsto (fun n => condBit ν (ω.take n) false + condBit ν (ω.take n) true)
      atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_condBit_sub hν hc hdom false, ae_tendsto_condBit_sub hν hc hdom true,
    ae_forall_prefixMass_pos P] with ω h₀ h₁ hp
  have h := (h₀.add h₁).add_const 1
  rw [zero_add, zero_add] at h
  refine h.congr fun n => ?_
  have := (isBitMeasure_prefixMass P).condBit_false_add_true (hp n).ne'
  linarith

/-- The normalised predictions of a dominating semimeasure converge too. -/
theorem ae_tendsto_normCondBit_sub :
    ∀ᵐ ω ∂P, ∀ b, Tendsto
      (fun n => normCondBit ν (ω.take n) b - condBit (prefixMass P) (ω.take n) b)
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_condBit_sub hν hc hdom false, ae_tendsto_condBit_sub hν hc hdom true,
    ae_tendsto_sum_condBit hν hc hdom, ae_forall_prefixMass_pos P] with ω h₀ h₁ hs hp b
  have hb : Tendsto (fun n => condBit ν (ω.take n) b - condBit (prefixMass P) (ω.take n) b)
      atTop (𝓝 0) := by
    cases b
    · exact h₀
    · exact h₁
  have hinv : Tendsto (fun n =>
      (condBit ν (ω.take n) false + condBit ν (ω.take n) true)⁻¹ - 1) atTop (𝓝 0) := by
    have := (hs.inv₀ one_ne_zero).sub_const 1
    rwa [inv_one, sub_self] at this
  have hmul := bdd_le_mul_tendsto_zero (f := fun n => condBit ν (ω.take n) b)
    (Eventually.of_forall fun n => hν.condBit_nonneg _ b)
    (Eventually.of_forall fun n => hν.condBit_le_one _ b) hinv
  have h := hb.add hmul
  rw [add_zero] at h
  refine h.congr fun n => ?_
  have hpos : ν (ω.take n) ≠ 0 :=
    ((mul_pos hc (hp n)).trans_le (hdom _)).ne'
  rw [normCondBit_eq_div hpos, div_eq_mul_inv]
  ring

end Dominated

end SOA.Solomonoff
