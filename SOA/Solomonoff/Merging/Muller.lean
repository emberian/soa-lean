import SOA.Solomonoff.Merging.Semimeasure
import SOA.Solomonoff.Muller.PriorMeasure

/-!
# Müller's Lemma 4.3 and Theorems 4.4, 5.2 for continuations of every length

`SOA.Solomonoff.Muller.Emergence` and `SOA.Solomonoff.Muller.PriorMeasure` prove Müller's
results (*Law without law*, Quantum 4, 301 (2020)) for the prediction of the *next bit*. Here
they are proved for the prediction of the next `k` bits, uniformly in `k` (`MergesAlong`), and,
for the algorithmic prior as a measure on sequences, for all events at once in total variation
(`condVariation`).

## Main results

* `ae_law_mergesAlong`: Lemma 4.3 for any semimeasure dominating a machine-computed measure;
  `Universal.ae_law_mergesAlong_M`, `Universal.ae_law_mergesAlong_algPrior` for a universal
  `M U` and its Solomonoff normalisation.
* `Universal.ae_law_eventually_sum_cond_ge`: asymptotic normalisation of `M U` over every
  horizon.
* `Universal.ae_law_tendsto_condVariation_algPriorMeasure`: the algorithmic prior, as a measure
  on sequences, merges in total variation with every machine-computed measure.
* `emergence_of_objective_reality_mergesAlong`: Theorem 5.2 for continuations of every length.
* `Simulates.algPriorMeasure_mergesAlong_ge`: Theorem 4.4 under the algorithmic prior, for
  continuations of every length.
* `Universal.ae_seqMeasure_mergesAlong`, `Universal.algPriorMeasure_mergesAlong_ge`: the same for
  every lower semicomputable measure (by Levin's theorem, `SOA.Solomonoff.Levin`).
* `Universal.ae_tendsto_cond_copy_word`: an instance: on almost every sequence of fair coin
  flips, a universal `M` comes to give every continuation `y` probability `2^{-|y|}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

variable {T U : MonoMachine Bool}

/-- Merging for all horizons contains the one-step statement of `PredictsAlong`. -/
theorem MergesAlong.predictsAlong {ν μ : List Bool → ℝ} {z : Tape} (h : MergesAlong ν μ z) :
    PredictsAlong ν μ z := fun b => h.tendsto_condWord_sub [b]

theorem condWord_toReal_M (U : MonoMachine Bool) (x y : List Bool) :
    condWord (fun x => (M U x).toReal) x y = (cond U x y).toReal := by
  rw [condWord, cond, ENNReal.toReal_div]

/-! ### Solomonoff induction for all horizons (Lemma 4.3) -/

/-- **Solomonoff induction for continuations of every length** (Müller, Lemma 4.3, general
form). If the semimeasure `ν` dominates the measure `M T`, then along almost every output stream
of `T` the predictions of `ν` for the next `k` bits merge with the true conditional
probabilities, uniformly in `k`. -/
theorem ae_law_mergesAlong {ν : List Bool → ℝ} (hT : IsBitMeasure fun x => (M T x).toReal)
    (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * (M T x).toReal ≤ ν x) :
    ∀ᵐ z ∂T.law, MergesAlong ν (fun x => (M T x).toReal) z := by
  have e : prefixMass T.law = fun x => (M T x).toReal := funext (prefixMass_law hT)
  have h := ae_mergesAlong (P := T.law) hν hc fun x => by
    rw [prefixMass_law hT]
    exact hdom x
  rwa [e] at h

/-- A universal `M` merges with every machine-computed measure, for all horizons. -/
theorem Universal.ae_law_mergesAlong_M (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, MergesAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z := by
  obtain ⟨w, hw⟩ := hU T
  exact ae_law_mergesAlong hT (isBitSemimeasure_M U) (c := 2⁻¹ ^ w.length) (by positivity)
    hw.toReal_dominates

/-- The algorithmic prior of a universal machine merges with every machine-computed measure, for
all horizons. -/
theorem Universal.ae_law_mergesAlong_algPrior (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z := by
  obtain ⟨w, hw⟩ := hU T
  exact ae_law_mergesAlong hT (isBitSemimeasure_algPrior U) (c := 2⁻¹ ^ w.length)
    (by positivity) fun x => (hw.toReal_dominates x).trans (toReal_M_le_algPrior U x)

/-- Asymptotic normalisation of a universal `M` for every horizon: along almost every stream of
a machine-computed measure, `M U` gives the continuations by `k` bits total probability tending
to `1`, uniformly in `k`. -/
theorem Universal.ae_law_eventually_sum_cond_ge (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      1 - ε ≤ ∑ y ∈ wordsOfLength k, (cond U (z.take n) y).toReal := by
  obtain ⟨w, hw⟩ := hU T
  have h := ae_eventually_sum_condWord_ge (P := T.law) (isBitSemimeasure_M U)
    (c := 2⁻¹ ^ w.length) (by positivity) fun x => by
      rw [prefixMass_law hT]
      exact hw.toReal_dominates x
  simpa only [condWord_toReal_M] using h

/-- The law of a machine-computed measure is absolutely continuous with respect to the
algorithmic prior of a universal machine. -/
theorem Universal.law_absolutelyContinuous_algPriorMeasure (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) : T.law ≪ algPriorMeasure U := by
  obtain ⟨w, hw⟩ := hU T
  exact (Measure.absolutelyContinuous_smul (c := 2⁻¹ ^ w.length) (by simp)).trans
    (Measure.absolutelyContinuous_of_le (hw.smul_law_le_algPriorMeasure hU hT))

/-- **Merging of opinions for the algorithmic prior.** As measures on infinite sequences, the
algorithmic prior of a universal machine and any machine-computed measure merge in total
variation: along almost every stream of the latter, their conditional probabilities of *every*
event about the stream come together. -/
theorem Universal.ae_law_tendsto_condVariation_algPriorMeasure (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      Tendsto (fun n => condVariation T.law (algPriorMeasure U) (z.take n)) atTop (𝓝 0) :=
  ae_tendsto_condVariation (hU.law_absolutelyContinuous_algPriorMeasure hT)

/-! ### Emergence of objective reality (Theorem 5.2) -/

/-- **Emergence of objective reality for continuations of every length** (Müller,
Theorem 5.2; the setting is that of `emergence_of_objective_reality`). With `P₃ʳᵈ = M B`
probability one, the first-person predictions `P₁ˢᵗ` for the next `k` observations, made with
the algorithmic prior of a universal `U` or with `M U` itself, merge with the third-person
probabilities, uniformly in `k`; and as measures on sequences the algorithmic prior and `B.law`
merge in total variation. -/
theorem emergence_of_objective_reality_mergesAlong {B : MonoMachine Bool} (hU : Universal U)
    (hB : IsBitMeasure fun x => (M B x).toReal) :
    ∀ᵐ z ∂B.law,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M B x).toReal) z ∧
      MergesAlong (fun x => (M U x).toReal) (fun x => (M B x).toReal) z ∧
      Tendsto (fun n => condVariation B.law (algPriorMeasure U) (z.take n)) atTop (𝓝 0) :=
  (hU.ae_law_mergesAlong_algPrior hB).and
    ((hU.ae_law_mergesAlong_M hB).and (hU.ae_law_tendsto_condVariation_algPriorMeasure hB))

/-! ### Asymptotic computability of statistics (Theorem 4.4) -/

/-- **Asymptotic computability of statistics for continuations of every length** (Müller,
Theorem 4.4). Let `U` be universal and simulate after the program `w` a machine `T` that
computes a measure. Then with probability at least `2^{-|w|}` under the algorithmic prior of
`U`, the predictions of the algorithmic prior (and of `M U`) for the next `k` bits merge with
those of `M T`, uniformly in `k`. -/
theorem Simulates.algPriorMeasure_mergesAlong_ge {w : List Bool} (hU : Universal U)
    (hs : Simulates U T w) (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z ∧
        MergesAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z := by
  have hae := (hU.ae_law_mergesAlong_algPrior hT).and (hU.ae_law_mergesAlong_M hT)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Nᶜ, hNm.compl, ?_, fun z hz => not_not.1 fun h => hz (hN h)⟩
  have h1 : T.law Nᶜ = 1 := by
    rw [measure_compl hNm (measure_ne_top _ _), hN0, measure_univ, tsub_zero]
  have := hs.smul_law_le_algPriorMeasure hU hT Nᶜ
  rwa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h1, mul_one] at this

/-! ### Lower semicomputable measures -/

section LowerSemicomputable

variable {μ : List Bool → ℝ≥0∞} (hμ : LowerSemicomputable μ) (hnil : μ [] = 1)
  (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x)
include hμ hnil hadd

/-- **Solomonoff induction and emergence of objective reality** (Müller, Lemma 4.3 and
Theorem 5.2) for an arbitrary lower semicomputable measure `μ` and continuations of every
length: with `μ`-probability one, the predictions of the algorithmic prior of a universal
machine, and those of its semimeasure `M U`, for the next `k` bits merge with those of `μ`,
uniformly in `k`; and the algorithmic prior merges with `μ` in total variation. -/
theorem Universal.ae_seqMeasure_mergesAlong (hU : Universal U) :
    ∀ᵐ z ∂seqMeasure μ,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z ∧
      MergesAlong (fun x => (M U x).toReal) (fun x => (μ x).toReal) z ∧
      Tendsto (fun n => condVariation (seqMeasure μ) (algPriorMeasure U) (z.take n))
        atTop (𝓝 0) := by
  obtain ⟨T, rfl, hT, hlaw⟩ := exists_monoMachine_law_eq_seqMeasure hμ hnil hadd
  rw [← hlaw]
  exact emergence_of_objective_reality_mergesAlong hU hT

/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4) for an arbitrary lower
semicomputable measure `μ` and continuations of every length: there is a constant `K` such that
with probability at least `2^{-K}` under the algorithmic prior, its predictions for the next `k`
bits merge with those of `μ`, uniformly in `k`. -/
theorem Universal.algPriorMeasure_mergesAlong_ge (hU : Universal U) :
    ∃ K : ℕ, ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, MergesAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z := by
  obtain ⟨T, rfl, hT, -⟩ := exists_monoMachine_law_eq_seqMeasure hμ hnil hadd
  obtain ⟨w, hw⟩ := hU T
  obtain ⟨S, hS, hm, h⟩ := hw.algPriorMeasure_mergesAlong_ge hU hT
  exact ⟨w.length, S, hS, hm, fun z hz => (h z hz).1⟩

end LowerSemicomputable

/-! ### An instance: fair coin flips -/

theorem condWord_copyMachine (x y : List Bool) :
    condWord (fun x => (M copyMachine x).toReal) x y = 2⁻¹ ^ y.length := by
  simp only [condWord, M_copyMachine, List.length_append, pow_add, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  field_simp

/-- A universal `M` learns the fair coin, for continuations of every length: on almost every
sequence of fair coin flips, the probability it predicts for each continuation `y` tends to
`2^{-|y|}`. -/
theorem Universal.ae_tendsto_cond_copy_word (hU : Universal U) :
    ∀ᵐ ω ∂tapeMeasure, ∀ y : List Bool,
      Tendsto (fun n => (cond U (ω.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) := by
  have h := hU.ae_law_mergesAlong_M isBitMeasure_M_copy
  rw [law_copyMachine] at h
  filter_upwards [h] with ω hω y
  have := (hω.tendsto_condWord_sub y).add_const (2⁻¹ ^ y.length)
  simpa only [condWord_copyMachine, condWord_toReal_M, sub_add_cancel, zero_add] using this

/-- The results of this file are not vacuous: the explicit universal machine, fed its own
algorithmic prior, has positive probability of producing a sequence along which its predictions
for continuations of every length merge with those of a fair coin. -/
example : ∃ K : ℕ, ∃ S : Set Tape, MeasurableSet S ∧
    2⁻¹ ^ K ≤ algPriorMeasure (universalMachine Bool) S ∧
    ∀ z ∈ S, ∀ y : List Bool,
      Tendsto (fun n => (cond (universalMachine Bool) (z.take n) y).toReal) atTop
        (𝓝 (2⁻¹ ^ y.length)) := by
  obtain ⟨w, hw⟩ := universalMachine_universal Bool copyMachine
  obtain ⟨S, hS, hm, h⟩ :=
    hw.algPriorMeasure_mergesAlong_ge (universalMachine_universal Bool) isBitMeasure_M_copy
  refine ⟨w.length, S, hS, hm, fun z hz y => ?_⟩
  have := ((h z hz).2.tendsto_condWord_sub y).add_const (2⁻¹ ^ y.length)
  simpa only [condWord_copyMachine, condWord_toReal_M, sub_add_cancel, zero_add] using this

end SOA.Solomonoff
