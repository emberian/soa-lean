import SOA.Papers.Autodidactic.Precedence
import SOA.Solomonoff.Merging.Density

/-!
# Precedence locks in on a random law: martingale convergence of the precedence urn

For a two-outcome measurement (outcomes `true`/`false`, the paper's "one out of a finite number
of answers" with two answers), the precedence rule with reservoir `a` (`Precedence.predictive`)
defines a law on infinite outcome sequences, `polyaMeasure a` (built with
`SOA.Solomonoff.seqMeasure`). The probability that the next outcome is `true`,

  `Zₙ = (a true + #true among the first n) / (∑ a + n)`  (`polyaFreq`),

is a martingale for the filtration of the first `n` outcomes. By Doob's convergence theorem it
converges almost surely, and so do the empirical frequencies (`tendsto_freq_sub_polyaFreq`). The
limit is random: it is not almost surely equal to any constant (`polyaLimit_not_ae_const`).

## Main results

* `polyaMeasure_cyl`: the cylinder probabilities are the urn's `seqProb`.
* `polyaFreq_martingale`: `Zₙ` is a martingale.
* `ae_tendsto_polyaLimit`: `Zₙ → Z∞` almost surely, with `Z∞ ∈ [0, 1]`.
* `integral_polyaLimit`: `E Z∞ = a true / ∑ a`.
* `polyaLimit_not_ae_const`: **lock-in to a random law.** If both outcomes have a positive
  reservoir, then for every `c`, `Z∞ ≠ c` with positive probability.
* `integral_sq_polyaFreq`, `variance_polyaLimit`: the exact spread,
  `Var Z∞ = μ (1 - μ) / (T + 1)` with `T = ∑ a` the size of the reservoir and `μ = a true / T`.
* `tendsto_freq_sub_polyaFreq`: for every sequence, the empirical frequency of `true` minus `Zₙ`
  tends to `0`, so the empirical frequencies converge to the same random limit.

## Fidelity

* **Source claim** (§4.2): "If that ensemble is large enough, the process of evolution via
  precedent converges to time-independent probabilities."
* **Proved**: convergence holds almost surely, but to a *random* law. Different runs (different
  "universes" following the same principle) settle on different probabilities, chosen by early
  accidents; no particular law is selected. With an empty reservoir the limit is the point mass on
  the first outcome (`Precedence.litProb_cons`). The qualifier "if that ensemble is large enough"
  is quantified by `variance_polyaLimit`: a reservoir of `T` precedents with frequency `μ` pins
  the eventual law to `μ` within standard deviation `√(μ(1-μ)/(T+1))`, and never exactly.
* Smolin's own source states the degenerate case: "the first result with no precedence would be
  chosen randomly and that result would be the sole precedent for the second result, which would
  imply that all future measurements would repeat the first random choice" (arXiv:1205.3707, §3),
  and restricts the principle to large ensembles; *The Autodidactic Universe* §4.2 keeps only the
  qualifier.
* **Not proved here**: the identification of the law of `Z∞` as `Beta(a true, a false)` (classical,
  e.g. via the moments `seqProb_eq`); only its non-degeneracy, which is what the verdict needs.
* **Negative test**: `polyaLimit_not_ae_const` is exactly the refutation of the nearby claim
  "precedence converges to a fixed law".
* **Non-vacuity**: the hypotheses `0 < a true`, `0 < a false` hold for any reservoir containing
  both outcomes, e.g. the uniform `a = 1` (Laplace's rule of succession).

## Bibliography

* S. Alexander et al., *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §4.2.
* L. Smolin, *Precedence and freedom in quantum physics*, arXiv:1205.3707 (2012), Postulate 6
  and §3.
* (Standard background, not re-read for this lane: Pólya's urn; Blackwell–MacQueen 1973.)
-/

open MeasureTheory Filter Topology SOA.Solomonoff
open scoped ENNReal

namespace SOA.Papers.Autodidactic

/-- The martingale identity of the precedence urn: the expected next predictive probability is
the current one. -/
theorem sum_predictive_append_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {a : Ω → ℝ}
    (hpos : 0 < ∑ j, a j) (h : List Ω) (k : Ω) :
    ∑ b, predictive a (h ++ [b]) k * predictive a h b = predictive a h k := by
  set T := ∑ j, a j + h.length with hT
  have hT0 : 0 < T := by positivity
  have hpred : ∀ b, predictive a (h ++ [b]) k =
      (a k + h.count k + if b = k then 1 else 0) / (T + 1) := by
    intro b
    rw [predictive, List.count_append, List.length_append, List.count_singleton]
    by_cases hb : b = k <;> simp [hb, hT] <;> ring
  simp_rw [hpred, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_predictive hpos, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq' k]
  rw [predictive, ← hT]
  field_simp

theorem predictive_le_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {a : Ω → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (h : List Ω) (k : Ω) : predictive a h k ≤ 1 := by
  rw [← sum_predictive hpos h]
  exact Finset.single_le_sum (fun j _ => predictive_nonneg ha h j) (Finset.mem_univ k)

variable {a : Bool → ℝ}

/-- The cylinder function of the precedence process on two outcomes. -/
noncomputable def polyaCyl (a : Bool → ℝ) (x : List Bool) : ℝ≥0∞ := ENNReal.ofReal (seqProb a x)

/-- The law of the precedence process on infinite two-outcome sequences. -/
noncomputable def polyaMeasure (a : Bool → ℝ) : Measure Tape := seqMeasure (polyaCyl a)

section Measure

variable (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j)
include ha hpos

theorem polyaCyl_add (x : List Bool) :
    polyaCyl a (x ++ [false]) + polyaCyl a (x ++ [true]) = polyaCyl a x := by
  rw [polyaCyl, polyaCyl, polyaCyl, ← ENNReal.ofReal_add (seqProb_nonneg ha _) (seqProb_nonneg ha _),
    ← sum_seqProb_append_singleton hpos x, Fintype.sum_bool, add_comm]

omit ha hpos in
theorem polyaCyl_nil : polyaCyl a [] = 1 := by simp [polyaCyl, seqProb, seqProbFrom]

theorem polyaMeasure_cyl (x : List Bool) :
    polyaMeasure a (cyl x) = ENNReal.ofReal (seqProb a x) :=
  seqMeasure_cyl (by rw [polyaCyl_nil]; exact ENNReal.one_ne_top) (polyaCyl_add ha hpos) x

omit ha hpos in
instance isProbabilityMeasure_polyaMeasure : IsProbabilityMeasure (polyaMeasure a) :=
  isProbabilityMeasure_seqMeasure polyaCyl_nil

theorem polyaMeasure_real_cyl (x : List Bool) : (polyaMeasure a).real (cyl x) = seqProb a x := by
  rw [measureReal_def, polyaMeasure_cyl ha hpos, ENNReal.toReal_ofReal (seqProb_nonneg ha x)]

end Measure

/-- The predictive probability `Zₙ` that the next outcome is `true`, after the first `n`. -/
noncomputable def polyaFreq (a : Bool → ℝ) (n : ℕ) (ω : Tape) : ℝ := predictive a (ω.take n) true

/-- The almost-sure limit of `Zₙ`. -/
noncomputable def polyaLimit (a : Bool → ℝ) : Tape → ℝ :=
  prefixFiltration.limitProcess (polyaFreq a) (polyaMeasure a)

section Martingale

variable (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j)
include ha hpos

open Classical in
/-- Integrals of a function of the first `n + 1` outcomes, as a sum over the first `n` and the
next one, against the urn's probabilities. -/
theorem integral_succ_eq_sum (G : List Bool → ℝ) (n : ℕ) (S : Set (List Bool)) :
    ∫ ω in {ω : Tape | ω.take n ∈ S}, G (ω.take (n + 1)) ∂(polyaMeasure a) =
      ∑ w ∈ wordsOfLength n, if w ∈ S then
        (G (w ++ [false]) * predictive a w false + G (w ++ [true]) * predictive a w true) *
          seqProb a w else 0 := by
  classical
  have hs : {ω : Tape | ω.take n ∈ S} =
      {ω : Tape | ω.take (n + 1) ∈ {y : List Bool | y.take n ∈ S}} := by
    ext ω; simp [Tape.take_take ω (Nat.le_succ n)]
  rw [hs, setIntegral_comp_take, sum_wordsOfLength_succ]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hlen : w.length = n := mem_wordsOfLength.1 hw
  have htake : ∀ b : Bool, (w ++ [b]).take n = w := fun b => by
    rw [← hlen]; exact List.take_left
  simp only [Set.mem_ofPred_eq, htake, polyaMeasure_real_cyl ha hpos, seqProb_append_singleton]
  split_ifs <;> ring

/-- The martingale step: `∫ₛ Zₙ = ∫ₛ Zₙ₊₁` on events about the first `n` outcomes. -/
theorem setIntegral_polyaFreq_succ (n : ℕ) (S : Set (List Bool)) :
    ∫ ω in {ω : Tape | ω.take n ∈ S}, polyaFreq a n ω ∂(polyaMeasure a) =
      ∫ ω in {ω : Tape | ω.take n ∈ S}, polyaFreq a (n + 1) ω ∂(polyaMeasure a) := by
  classical
  unfold polyaFreq
  have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true) n S
  rw [h, setIntegral_comp_take (fun x => predictive a x true)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [polyaMeasure_real_cyl ha hpos]
  have := sum_predictive_append_mul hpos w true
  rw [Fintype.sum_bool] at this
  have e : predictive a (w ++ [false]) true * predictive a w false +
      predictive a (w ++ [true]) true * predictive a w true = predictive a w true := by linarith
  split_ifs
  · rw [e]
  · rfl

/-- **The predictive probabilities form a martingale.** -/
theorem polyaFreq_martingale : Martingale (polyaFreq a) prefixFiltration (polyaMeasure a) := by
  refine martingale_of_setIntegral_eq_succ
    (fun n => stronglyMeasurable_prefixFiltration_comp_take (fun x => predictive a x true) n)
    (fun n => integrable_comp_take _ (fun x => predictive a x true) n) ?_
  intro n s hs
  obtain ⟨S, rfl⟩ := measurableSet_prefixFiltration_iff.1 hs
  exact setIntegral_polyaFreq_succ ha hpos n S

theorem polyaFreq_mem_Icc (n : ℕ) (ω : Tape) : polyaFreq a n ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨predictive_nonneg ha _ _, predictive_le_one ha hpos _ _⟩

/-- **Almost-sure convergence.** `Zₙ` converges almost surely to `Z∞ ∈ [0, 1]`. -/
theorem ae_tendsto_polyaLimit :
    ∀ᵐ ω ∂(polyaMeasure a), Tendsto (fun n => polyaFreq a n ω) atTop (𝓝 (polyaLimit a ω)) ∧
      polyaLimit a ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hbdd : ⨆ n, eLpNorm (polyaFreq a n) 1 (polyaMeasure a) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.one_lt_top)
    refine (eLpNorm_le_of_ae_bound
      ((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable
      (C := 1) (ae_of_all _ fun ω => ?_)).trans (by simp)
    have h := polyaFreq_mem_Icc ha hpos n ω
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  filter_upwards [(polyaFreq_martingale ha hpos).submartingale.ae_tendsto_limitProcess hbdd]
    with ω hω
  exact ⟨hω, isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n =>
    polyaFreq_mem_Icc ha hpos n ω)⟩

theorem integral_polyaFreq (n : ℕ) :
    ∫ ω, polyaFreq a n ω ∂(polyaMeasure a) = a true / ∑ j, a j := by
  induction n with
  | zero => simp [polyaFreq, predictive, Tape.take, probReal_univ]
  | succ n ih =>
    rw [← ih]
    have h := setIntegral_polyaFreq_succ ha hpos n Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at h
    exact h.symm

/-- The second moment of `Zₙ` is nondecreasing (conditional Jensen, by hand). -/
theorem integral_sq_polyaFreq_le_succ (n : ℕ) :
    ∫ ω, polyaFreq a n ω ^ 2 ∂(polyaMeasure a) ≤
      ∫ ω, polyaFreq a (n + 1) ω ^ 2 ∂(polyaMeasure a) := by
  classical
  have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true ^ 2) n Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, ite_true] at h
  unfold polyaFreq
  rw [h, integral_comp_take (fun x => predictive a x true ^ 2) n]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [polyaMeasure_real_cyl ha hpos]
  refine mul_le_mul_of_nonneg_right ?_ (seqProb_nonneg ha w)
  have hm := sum_predictive_append_mul hpos w true
  have hs := sum_predictive hpos w
  rw [Fintype.sum_bool] at hm hs
  have hpf := predictive_nonneg ha w false
  have hpt := predictive_nonneg ha w true
  set pt := predictive a w true
  set pf := predictive a w false
  set zt := predictive a (w ++ [true]) true
  set zf := predictive a (w ++ [false]) true
  have key : zf ^ 2 * pf + zt ^ 2 * pt - (zt * pt + zf * pf) ^ 2 = pf * pt * (zt - zf) ^ 2 := by
    have : pf = 1 - pt := by linarith
    rw [this]; ring
  have hsq : pt ^ 2 = (zt * pt + zf * pf) ^ 2 := by rw [hm]
  nlinarith [mul_nonneg (mul_nonneg hpf hpt) (sq_nonneg (zt - zf))]

omit ha in
/-- One step of the urn raises the conditional second moment by the conditional variance
`z (1 - z) / (∑ a + n + 1)²`. -/
theorem sq_step (w : List Bool) :
    predictive a (w ++ [false]) true ^ 2 * predictive a w false +
        predictive a (w ++ [true]) true ^ 2 * predictive a w true =
      predictive a w true ^ 2 +
        (predictive a w true - predictive a w true ^ 2) / (∑ j, a j + w.length + 1) ^ 2 := by
  have hs := sum_predictive hpos w
  rw [Fintype.sum_bool] at hs
  have hpf : predictive a w false = 1 - predictive a w true := by linarith
  rw [hpf]
  set S := ∑ j, a j + (w.length : ℝ) with hS
  have hS0 : 0 < S := by positivity
  have hzt : predictive a (w ++ [true]) true = (a true + w.count true + 1) / (S + 1) := by
    simp [predictive, List.count_append, hS]; ring_nf
  have hzf : predictive a (w ++ [false]) true = (a true + w.count true) / (S + 1) := by
    simp [predictive, List.count_append, hS]; ring_nf
  have hpt : predictive a w true = (a true + w.count true) / S := by simp [predictive, hS]
  rw [hzt, hzf, hpt]
  field_simp
  ring

/-- The exact second moment: `E Zₙ² = μ - μ (1 - μ) T (T + n + 1) / ((T + 1)(T + n))` with
`T = ∑ a`, `μ = a true / T`. -/
theorem integral_sq_polyaFreq (n : ℕ) :
    ∫ ω, polyaFreq a n ω ^ 2 ∂(polyaMeasure a) =
      (a true / ∑ j, a j) - (a true / ∑ j, a j) * (1 - a true / ∑ j, a j) *
        ((∑ j, a j) * ((∑ j, a j) + n + 1) / (((∑ j, a j) + 1) * ((∑ j, a j) + n))) := by
  classical
  set T := ∑ j, a j with hT
  set μ := a true / T with hμ
  have hT0 : 0 < T := hpos
  induction n with
  | zero =>
    simp only [polyaFreq, Tape.take, List.ofFn_zero, integral_const, probReal_univ, smul_eq_mul,
      one_mul, Nat.cast_zero, add_zero]
    simp only [predictive, List.count_nil, List.length_nil, Nat.cast_zero, add_zero, ← hT, ← hμ]
    field_simp
    ring
  | succ n ih =>
    have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true ^ 2) n Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, ite_true] at h
    have hstep : ∀ w ∈ wordsOfLength n,
        (predictive a (w ++ [false]) true ^ 2 * predictive a w false +
          predictive a (w ++ [true]) true ^ 2 * predictive a w true) * seqProb a w =
        predictive a w true ^ 2 * seqProb a w +
          (predictive a w true * seqProb a w - predictive a w true ^ 2 * seqProb a w) /
            (T + n + 1) ^ 2 := by
      intro w hw
      rw [sq_step hpos w, mem_wordsOfLength.1 hw]
      ring
    have hm1 := integral_polyaFreq ha hpos n
    have hm2 := ih
    unfold polyaFreq at hm1 hm2 ⊢
    rw [integral_comp_take (fun x => predictive a x true) n] at hm1
    rw [integral_comp_take (fun x => predictive a x true ^ 2) n] at hm2
    simp only [polyaMeasure_real_cyl ha hpos] at hm1 hm2
    rw [← hT, ← hμ] at hm1
    rw [h, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_sub_distrib, hm1, hm2]
    push_cast
    have h1 : (0 : ℝ) < T + n := by positivity
    field_simp
    ring

end Martingale

section Limit

variable (ht : 0 < a true) (hf : 0 < a false)
include ht hf

private theorem ha_of : ∀ k, 0 ≤ a k := fun k => by cases k <;> [exact hf.le; exact ht.le]

private theorem hpos_of : 0 < ∑ j, a j := by rw [Fintype.sum_bool]; linarith

/-- The first step strictly raises the second moment. -/
theorem sq_integral_lt_integral_sq_polyaFreq_one :
    (a true / ∑ j, a j) ^ 2 < ∫ ω, polyaFreq a 1 ω ^ 2 ∂(polyaMeasure a) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  classical
  have h := integral_succ_eq_sum ha hpos (fun x => predictive a x true ^ 2) 0 Set.univ
  have hw0 : wordsOfLength 0 = {[]} := by
    ext x; simp [mem_wordsOfLength, List.length_eq_zero_iff]
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, ite_true, hw0,
    Finset.sum_singleton, List.nil_append] at h
  unfold polyaFreq
  rw [h]
  have hT : a true + a false = ∑ j, a j := by rw [Fintype.sum_bool]
  simp only [seqProb, seqProbFrom, mul_one, predictive, List.count_nil, List.length_nil,
    Nat.cast_zero, add_zero, List.count_singleton, List.length_singleton, Nat.cast_one,
    ← hT]
  simp only [beq_self_eq_true, ite_true, show (false == true) = false from rfl,
    Bool.false_eq_true, ite_false, Nat.cast_one, Nat.cast_zero, add_zero]
  have hT0 : 0 < a true + a false := by linarith
  rw [← sub_pos]
  have : (a true / (a true + a false + 1)) ^ 2 * (a false / (a true + a false)) +
      ((a true + 1) / (a true + a false + 1)) ^ 2 * (a true / (a true + a false)) -
      (a true / (a true + a false)) ^ 2 =
      a true * a false / ((a true + a false) ^ 2 * (a true + a false + 1) ^ 2) := by
    field_simp
    ring
  rw [this]
  positivity

/-- `E Z∞ = a true / ∑ a`. -/
theorem integral_polyaLimit :
    ∫ ω, polyaLimit a ω ∂(polyaMeasure a) = a true / ∑ j, a j := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := polyaFreq_mem_Icc ha hpos n ω
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.1)
  simp_rw [integral_polyaFreq ha hpos] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- `E Z∞² > (E Z∞)²`. -/
theorem sq_integral_lt_integral_sq_polyaLimit :
    (a true / ∑ j, a j) ^ 2 < ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable.pow 2))
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := polyaFreq_mem_Icc ha hpos n ω
      simp only [Pi.pow_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [h.1, h.2])
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.1.pow 2)
  have hmono : Monotone fun n => ∫ ω, polyaFreq a (n + 1) ω ^ 2 ∂(polyaMeasure a) :=
    monotone_nat_of_le_succ fun n => integral_sq_polyaFreq_le_succ ha hpos (n + 1)
  have hge : ∫ ω, polyaFreq a 1 ω ^ 2 ∂(polyaMeasure a) ≤
      ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) :=
    ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 hlim)
      (Eventually.of_forall fun n => hmono (Nat.zero_le n))
  exact (sq_integral_lt_integral_sq_polyaFreq_one ht hf).trans_le hge

/-- **Lock-in to a random law.** When both outcomes have a positive reservoir, the limiting
probability of `true` is not almost surely equal to any constant: different runs of the
precedence process settle on different laws. -/
theorem polyaLimit_not_ae_const (c : ℝ) :
    ¬ (polyaLimit a =ᵐ[polyaMeasure a] fun _ => c) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  intro hc
  have h1 := integral_polyaLimit ht hf
  have h2 := sq_integral_lt_integral_sq_polyaLimit ht hf
  rw [integral_congr_ae hc] at h1
  have hc2 : (fun ω => polyaLimit a ω ^ 2) =ᵐ[polyaMeasure a] fun _ => c ^ 2 :=
    hc.mono fun ω h => by simp [h]
  rw [integral_congr_ae hc2] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1 h2
  rw [← h1] at h2
  exact lt_irrefl _ h2

/-- **The exact spread of the random limit**: `Var Z∞ = μ (1 - μ) / (∑ a + 1)` with
`μ = a true / ∑ a`. A larger reservoir ("if that ensemble is large enough") concentrates the
limit law near `μ`, but for every finite reservoir it stays random. -/
theorem variance_polyaLimit :
    ∫ ω, (polyaLimit a ω - a true / ∑ j, a j) ^ 2 ∂(polyaMeasure a) =
      (a true / ∑ j, a j) * (1 - a true / ∑ j, a j) / ((∑ j, a j) + 1) := by
  have ha := ha_of ht hf
  have hpos := hpos_of ht hf
  set T := ∑ j, a j with hT
  set μ := a true / T with hμ
  have hT0 : 0 < T := hpos
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (((polyaFreq_martingale ha hpos).integrable n).aestronglyMeasurable.pow 2))
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := polyaFreq_mem_Icc ha hpos n ω
      simp only [Pi.pow_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [h.1, h.2])
    ((ae_tendsto_polyaLimit ha hpos).mono fun ω h => h.1.pow 2)
  simp only [Pi.pow_apply] at hlim
  simp_rw [integral_sq_polyaFreq ha hpos, ← hT, ← hμ] at hlim
  have hrat : Tendsto (fun n : ℕ => T * (T + n + 1) / ((T + 1) * (T + n))) atTop
      (𝓝 (T / (T + 1))) := by
    have hev : ∀ n : ℕ, T * (T + n + 1) / ((T + 1) * (T + n)) =
        T / (T + 1) * (1 + 1 / (T + n)) := fun n => by
      have : (0 : ℝ) < T + n := by positivity
      field_simp
    simp_rw [hev]
    have h0 : Tendsto (fun n : ℕ => 1 / (T + (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa using (h0.const_add 1).const_mul (T / (T + 1))
  have hlim2 := (hrat.const_mul (μ * (1 - μ))).const_sub μ
  have hsq : ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) = μ - μ * (1 - μ) * (T / (T + 1)) :=
    tendsto_nhds_unique hlim (by simpa [mul_assoc] using hlim2)
  have hint : Integrable (polyaLimit a) (polyaMeasure a) := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Filtration.stronglyMeasurable_limitProcess.mono
        (iSup_le fun n => prefixFiltration.le n)).aestronglyMeasurable
    · filter_upwards [ae_tendsto_polyaLimit ha hpos] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]; exact h.2.2
  have hint2 : Integrable (fun ω => polyaLimit a ω ^ 2) (polyaMeasure a) := by
    refine Integrable.of_bound (C := 1) (hint.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_tendsto_polyaLimit ha hpos] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [h.2.1, h.2.2]
  have hexp : ∀ ω, (polyaLimit a ω - μ) ^ 2 = polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω + μ ^ 2 :=
    fun ω => by ring
  simp_rw [hexp]
  have e1 : ∫ ω, (polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω + μ ^ 2) ∂(polyaMeasure a) =
      ∫ ω, (polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω) ∂(polyaMeasure a) +
        ∫ _, μ ^ 2 ∂(polyaMeasure a) :=
    integral_add (hint2.sub (hint.const_mul _)) (integrable_const _)
  have e2 : ∫ ω, (polyaLimit a ω ^ 2 - 2 * μ * polyaLimit a ω) ∂(polyaMeasure a) =
      ∫ ω, polyaLimit a ω ^ 2 ∂(polyaMeasure a) -
        ∫ ω, 2 * μ * polyaLimit a ω ∂(polyaMeasure a) :=
    integral_sub hint2 (hint.const_mul _)
  rw [e1, e2, integral_const_mul, hsq, integral_polyaLimit ht hf, integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← hT, ← hμ]
  field_simp
  ring

end Limit

/-- The empirical frequency of `true` and the predictive probability `Zₙ` merge on every
sequence, so the empirical frequencies converge wherever `Zₙ` does. -/
theorem tendsto_freq_sub_polyaFreq (ha : ∀ k, 0 ≤ a k) (hpos : 0 < ∑ j, a j) (ω : Tape) :
    Tendsto (fun n : ℕ => ((ω.take n).count true : ℝ) / n - polyaFreq a n ω) atTop (𝓝 0) := by
  set T := ∑ j, a j
  have hbound : ∀ n : ℕ, 0 < n →
      |((ω.take n).count true : ℝ) / n - polyaFreq a n ω| ≤ (T + a true) / (T + n) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hc0 : (0 : ℝ) ≤ (ω.take n).count true := by positivity
    have hcn : ((ω.take n).count true : ℝ) ≤ n := by
      have := List.count_le_length (a := true) (l := ω.take n)
      rw [Tape.length_take] at this; exact_mod_cast this
    have hat := ha true
    set c : ℝ := ((ω.take n).count true : ℝ)
    have hZ : polyaFreq a n ω = (a true + c) / (T + n) := by
      simp [polyaFreq, predictive, Tape.length_take, T, c]
    have hden : 0 < (n : ℝ) * (T + n) := mul_pos hnpos (by linarith)
    have heq : c / n - (a true + c) / (T + n) = (c * T - n * a true) / (n * (T + n)) := by
      field_simp
      ring
    have habs : |c * T - n * a true| ≤ n * (T + a true) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hc0 hat, mul_nonneg (le_of_lt hpos) hc0,
        mul_nonneg hnpos.le hat, mul_nonneg hnpos.le hpos.le]
    rw [hZ, heq, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by linarith)]
    calc |c * T - n * a true| * (T + n) ≤ n * (T + a true) * (T + n) :=
          mul_le_mul_of_nonneg_right habs (by linarith)
      _ = (T + a true) * (n * (T + n)) := by ring
  have hlim : Tendsto (fun n : ℕ => (T + a true) / (T + n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => T + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop _
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]; exact hbound n hn

end SOA.Papers.Autodidactic
