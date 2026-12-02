import SOA.Solomonoff.Merging.Semimeasure
import SOA.Solomonoff.Muller.PriorMeasure

set_option autoImplicit false

/-!
# Müller's Lemma 4.3 and Theorems 4.4, 5.2, for continuations of every length

Müller, *Law without law* (Quantum 4, 301 (2020)): Lemma 4.3 (Solomonoff induction),
Theorem 4.4 (asymptotic computability of statistics), Assumption 5.1 and Theorem 5.2 (emergence
of objective reality). Müller states them for the prediction of the next bit. Here they are
proved for the prediction of the next `k` bits, uniformly in `k` (`MergesAlong`; the one-bit
statement is `MergesAlong.tendsto_condWord_sub` at `y = [b]`, with `condWord_singleton`), for
every semimeasure `ν` that dominates `M U` for a universal `U`. The two cases Müller has in mind
are `ν = M U` (`hM := fun _ => le_rfl`) and his algorithmic prior `ν = algPrior U`
(`hM := toReal_M_le_algPrior U`). For the algorithmic prior as a measure on sequences, merging
holds for all events at once, in total variation (`condVariation`).

## Main results

* `Universal.ae_law_mergesAlong`: Lemma 4.3 for every semimeasure dominating `M U`, along the
  stream of every machine-computed measure.
* `Universal.ae_law_mergesAlong_algPrior`: Theorem 5.2 (the instance `ν = algPrior U`).
* `Universal.ae_law_eventually_sum_cond_ge`: asymptotic normalisation of `M U` over every
  horizon.
* `Universal.ae_law_tendsto_condVariation_algPriorMeasure`: the algorithmic prior, as a measure
  on sequences, merges in total variation with every machine-computed measure.
* `Universal.ae_seqMeasure_mergesAlong`, `Universal.algPriorMeasure_mergesAlong_ge`: Lemma 4.3,
  Theorem 5.2 and Theorem 4.4 for every lower semicomputable measure, with no machine in the
  statement (by Levin's theorem, `SOA.Solomonoff.Levin`).
* `Universal.ae_tendsto_cond_copy_word`: an instance: on almost every sequence of fair coin
  flips, a universal `M` comes to give every continuation `y` probability `2^{-|y|}`.

The tape-measure form of Theorem 4.4 (the universal machine itself, fed fair coins, writes with
probability at least `2^{-K}` a stream along which its predictions merge with those of `T`) is
`Simulates.exists_tapeMeasure_ge_of_ae_law` applied to `Universal.ae_law_mergesAlong`; the closing
`example` is an instance.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

variable {T U : MonoMachine Bool}

theorem condWord_toReal_M (U : MonoMachine Bool) (x y : List Bool) :
    condWord (fun x => (M U x).toReal) x y = (cond U x y).toReal := by
  rw [condWord, cond, ENNReal.toReal_div]

/-! ### Solomonoff induction for all horizons (Lemma 4.3) -/

section Dominating

variable {ν : List Bool → ℝ} (hU : Universal U) (hT : IsBitMeasure fun x => (M T x).toReal)
  (hν : IsBitSemimeasure ν) (hM : ∀ x, (M U x).toReal ≤ ν x)
include hU hT hν hM

/-- **Solomonoff induction for continuations of every length** (Müller, Lemma 4.3). Let `ν` be a
semimeasure dominating `M U` for a universal `U`, and let `T` compute a measure. Along almost
every output stream of `T`, the predictions of `ν` for the next `k` bits merge with the true
conditional probabilities, uniformly in `k`. -/
theorem Universal.ae_law_mergesAlong :
    ∀ᵐ z ∂T.law, MergesAlong ν (fun x => (M T x).toReal) z := by
  obtain ⟨w, hw⟩ := hU T
  have h := ae_mergesAlong (P := T.law) hν (c := 2⁻¹ ^ w.length) (by positivity) fun x => by
    rw [prefixMass_law hT]
    exact (hw.toReal_dominates x).trans (hM x)
  rwa [funext (prefixMass_law hT)] at h

end Dominating

/-- **Emergence of objective reality** (Müller, Theorem 5.2), for continuations of every length.
Assumption 5.1 is made precise as follows. Bob's third-person description, the computational
process of Alice's world followed by the locator function `f_B`, is a monotone machine `B` driven
by fair coin flips whose output (Bob's observer state) keeps growing: `M B` is a measure, which
holds in particular if the output grows on every tape (`isBitMeasure_of_outputsForever`).
`P₃ʳᵈ` is `M B`, the law of Bob's stream is `B.law`, and `P₁ˢᵗ` is the algorithmic prior
`algPrior U` of a universal `U`. Then with `P₃ʳᵈ`-probability one the first-person predictions
for the next `k` observations merge with the third-person ones, uniformly in `k`. As measures on
sequences the two merge in total variation as well
(`Universal.ae_law_tendsto_condVariation_algPriorMeasure`). -/
theorem Universal.ae_law_mergesAlong_algPrior (hU : Universal U)
    (hB : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z :=
  hU.ae_law_mergesAlong hB (isBitSemimeasure_algPrior U) (toReal_M_le_algPrior U)

/-- Asymptotic normalisation of a universal `M` for every horizon: along almost every stream of
a machine-computed measure, `M U` gives the continuations by `k` bits total probability tending
to `1`, uniformly in `k`. -/
theorem Universal.ae_law_eventually_sum_cond_ge (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      1 - ε ≤ ∑ y ∈ words Bool k, (cond U (z.take n) y).toReal := by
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

/-! ### Lower semicomputable measures -/

section LowerSemicomputable

variable {μ : List Bool → ℝ≥0∞} (hμ : LowerSemicomputable μ) (hnil : μ [] = 1)
  (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x)
  {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν) (hM : ∀ x, (M U x).toReal ≤ ν x)
include hμ hnil hadd hν hM

/-- **Solomonoff induction and emergence of objective reality** (Müller, Lemma 4.3 and
Theorem 5.2) for an arbitrary lower semicomputable measure `μ` and continuations of every
length: with `μ`-probability one, the predictions of every semimeasure `ν` dominating `M U`, for
a universal `U`, for the next `k` bits merge with those of `μ`, uniformly in `k`; and the
algorithmic prior merges with `μ` in total variation. -/
theorem Universal.ae_seqMeasure_mergesAlong (hU : Universal U) :
    ∀ᵐ z ∂seqMeasure μ, MergesAlong ν (fun x => (μ x).toReal) z ∧
      Tendsto (fun n => condVariation (seqMeasure μ) (algPriorMeasure U) (z.take n))
        atTop (𝓝 0) := by
  obtain ⟨T, rfl, hT, hlaw⟩ := exists_monoMachine_law_eq_seqMeasure hμ hnil hadd
  rw [← hlaw]
  exact (hU.ae_law_mergesAlong hT hν hM).and (hU.ae_law_tendsto_condVariation_algPriorMeasure hT)

/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4) for an arbitrary lower
semicomputable measure `μ` and continuations of every length: there is a constant `K`, the length
of a program making `U` emulate a machine for `μ`, such that with probability at least `2^{-K}`
under the algorithmic prior, the predictions of every semimeasure `ν` dominating `M U` for the
next `k` bits merge with those of `μ`, uniformly in `k`. -/
theorem Universal.algPriorMeasure_mergesAlong_ge (hU : Universal U) :
    ∃ K : ℕ, ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, MergesAlong ν (fun x => (μ x).toReal) z := by
  obtain ⟨T, rfl, hT, -⟩ := exists_monoMachine_law_eq_seqMeasure hμ hnil hadd
  obtain ⟨w, hw⟩ := hU T
  exact ⟨w.length, hw.exists_algPriorMeasure_ge_of_ae_law hU hT (hU.ae_law_mergesAlong hT hν hM)⟩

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
  have h := hU.ae_law_mergesAlong isBitMeasure_M_copy (isBitSemimeasure_M U) fun _ => le_rfl
  rw [law_copyMachine] at h
  filter_upwards [h] with ω hω y
  have := (hω.tendsto_condWord_sub y).add_const (2⁻¹ ^ y.length)
  simpa only [condWord_copyMachine, condWord_toReal_M, sub_add_cancel, zero_add] using this

/-- The results of this file are not vacuous, in either form of Theorem 4.4: the explicit
universal machine, fed fair coins, has positive probability of writing an infinite stream along
which its own predictions for continuations of every length merge with those of a fair coin; and
the same holds under its own algorithmic prior. -/
example : ∃ K : ℕ,
    (∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ tapeMeasure S ∧
      ∀ ω ∈ S, (universalMachine Bool).OutputsForever ω ∧ ∀ y : List Bool,
        Tendsto (fun n => (cond (universalMachine Bool)
          (((universalMachine Bool).outSeq ω).take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length))) ∧
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ algPriorMeasure (universalMachine Bool) S ∧
      ∀ z ∈ S, ∀ y : List Bool,
        Tendsto (fun n => (cond (universalMachine Bool) (z.take n) y).toReal) atTop
          (𝓝 (2⁻¹ ^ y.length)) := by
  have hU := universalMachine_universal Bool
  obtain ⟨w, hw⟩ := hU copyMachine
  have hae := hU.ae_law_mergesAlong isBitMeasure_M_copy (isBitSemimeasure_M _) fun _ => le_rfl
  have key : ∀ z, MergesAlong (fun x => (M (universalMachine Bool) x).toReal)
      (fun x => (M copyMachine x).toReal) z → ∀ y : List Bool,
      Tendsto (fun n => (cond (universalMachine Bool) (z.take n) y).toReal) atTop
        (𝓝 (2⁻¹ ^ y.length)) := fun z hz y => by
    have := (hz.tendsto_condWord_sub y).add_const (2⁻¹ ^ y.length)
    simpa only [condWord_copyMachine, condWord_toReal_M, sub_add_cancel, zero_add] using this
  obtain ⟨S, hS, hm, h⟩ := hw.exists_tapeMeasure_ge_of_ae_law isBitMeasure_M_copy hae
  obtain ⟨S', hS', hm', h'⟩ := hw.exists_algPriorMeasure_ge_of_ae_law hU isBitMeasure_M_copy hae
  exact ⟨w.length, ⟨S, hS, hm, fun ω hω => ⟨(h ω hω).1, key _ (h ω hω).2⟩⟩,
    S', hS', hm', fun z hz => key z (h' z hz)⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.Universal.ae_law_mergesAlong
#print axioms SOA.Solomonoff.Universal.ae_seqMeasure_mergesAlong
#print axioms SOA.Solomonoff.Universal.algPriorMeasure_mergesAlong_ge
