import Mathlib.Probability.ConditionalExpectation
import SOA.Solomonoff.Combinators
import SOA.Solomonoff.Muller.Emergence
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Computational ontological models, multi-observer emergence, and probabilistic changelings

Müller, *Law without law* (Quantum 4, 301 (2020), §4.2 Definition 4.5, §5 Assumption 5.1,
Theorem 5.2, Observation 5.3) and *Algorithmic idealism* (arXiv:2412.02826, §VI.B–D) study when
two observers can share an emergent external world when first-person transitions are governed by
universal algorithmic probability `algPrior U` rather than a fundamental physical embedding.

`SOA.Solomonoff.Muller.Emergence` stated Theorem 5.2 on a single `MonoMachine Bool` with no
evolving world state space `Ω`, no external observer Alice, no observer-locator `locateB`, and
only when the machine outputs forever with probability `1`. This module builds the multi-observer
ontological model and proves both the emergence theorem and its finite-age obstruction:

## Main definitions

* `OntologicalWorld Ω`: a computational ontological world over a countable state alphabet `Ω`
  (`Primcodable Ω`), consisting of an evolving stochastic world process `world : MonoMachine Ω`
  driven by fair-coin tape randomness, Alice's monotone readout `alice : List Ω → List Bool`, and
  Bob's monotone observer-locator `locateB : List Ω → List Bool`. Neither observer is assumed to
  exist or survive on all world trajectories.
* `OntologicalWorld.SurvivesA`, `OntologicalWorld.SurvivesB`: the measurable events of world
  trajectories along which Alice's or Bob's located memory grows without bound.
* `OntologicalWorld.thirdPersonLaw`: Bob's third-person conditional stream distribution `P₃ʳᵈ` on
  infinite bit sequences, defined as the pushforward of `tapeMeasure[|O.SurvivesB]` under
  `O.bobMachine.outSeq`.
* `worldLocatorAdapter`: a fixed universal adapter machine combining a `PrefixMachine Code`
  description of Bob's locator `locateB` with a `MonoMachine Ω` description of the world `W`.
* `changelingMachine`: a uniform machine producing any finite observer state `x` from its prefix
  code on `V` followed by a deviant continuation bit `b`.

## Main results

* `OntologicalWorld.measurableSet_survivesB`, `OntologicalWorld.isProbabilityMeasure_thirdPersonLaw`,
  `OntologicalWorld.thirdPersonLaw_cyl`: on any positive-probability survival event
  `tapeMeasure O.SurvivesB ≠ 0`, `O.thirdPersonLaw` is a genuine probability measure on `Tape`
  whose cylinder mass is `tapeMeasure (O.SurvivesB ∩ Produces O.bobMachine x) / tapeMeasure O.SurvivesB`.
* `OntologicalWorld.ae_emergent_objective_reality` (**Multi-Observer Theorem 5.2**): whenever
  `tapeMeasure O.SurvivesB ≠ 0` and `U` simulates `(O.world, O.locateB)` after a program `w`,
  `O.thirdPersonLaw ≪ algPriorMeasure U`; for `O.thirdPersonLaw`-almost every Bob trajectory `z`,
  every dominating semimeasure (`M U` and `algPrior U`) merges uniformly over all `k`-bit horizons
  (`MergesAlong`) with `O.thirdPersonLaw`, and `algPriorMeasure U` merges in total variation
  (`condVariation`); moreover, under `algPriorMeasure U` itself, merging occurs with probability at
  least `2⁻¹ ^ w.length * tapeMeasure O.SurvivesB`.
* `OntologicalWorld.ae_joint_world_sharing`: on `tapeMeasure`-almost every world trajectory in
  `O.SurvivesA ∩ O.SurvivesB` (when each survival event has positive probability), Alice's and Bob's first-person universal priors
  simultaneously merge with their respective third-person laws induced by the shared world `O`.
* `OntologicalWorld.exists_simulates_bobMachine_le`: world-plus-locator subadditivity: if `U_Ω`
  simulates `O.world` with program `wW` and `cB : Code` computes `O.locateB`, then `U` simulates
  `O.bobMachine` with a program of length at most `wW.length + V.KP cB + C`.
* `probabilistic_zombie_lower_bound`, `complexity_lower_bound_of_agreement` (**Observation 5.3,
  universal changeling lower bound**): for every universal `U` and prefix machine `V` on
  `List Bool`, there is `c : ℕ` independent of the ontological world `O` such that at *every*
  finite observer state `x` and bit `b`, even when `O` forbids `b` (`P₃ʳᵈ(b | x) = 0`), Bob's
  unnormalized predictive probability satisfies the sharp lower bound
  `2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ cond U x [b]` (`probabilistic_zombie_ratio`). Objective-reality
  agreement to within `ε` therefore forces `(2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal / (M U x).toReal ≤ ε`.
* `one_step_zombie_breakdown`, `horizon_zombie_breakdown` (**Observation 5.3, sharpness**): for
  every universal `U` and every `ε > 0`, there exist ontological worlds `O` with
  `tapeMeasure O.SurvivesB = 1` (so Theorem 5.2 holds asymptotically!) and reachable states `x`
  where `condVariation O.thirdPersonLaw (algPriorMeasure U) x > 1 - ε`, together with worlds whose
  shortest simulation program on `U` provably exceeds any prescribed complexity threshold `L`.
* `meteoriteWorld`: concrete multi-observer non-vacuity witness where Alice survives with
  probability `1` and Bob survives a meteorite hazard with probability `1/2`.
* `OntologicalWorld.PublicChannel`, `OntologicalWorld.PublicChannel.ae_intersubjective_public_prediction`:
  when `O` carries a shared public communication/report stream readable from both `alice` and
  `locateB` on `SurvivesPublic`, Alice's and Bob's first-person universal priors `algPrior U_A`,
  `algPrior U_B` both merge with the third-person public report law and merge with **each other**
  in total variation (`condVariation`), with concrete witness `meteoritePublicChannel`.
* `l2_disagreement_le_of_bounded_precision_reports` bounds the limiting squared disagreement
  for two private filtrations exchanging reports of any bounded real random variable.
  `OntologicalWorld.ae_agreement_dyadicReports` constructs the exchange from both observers'
  finite private readings and their public dyadic reports. In `splitSignalWorld`, Alice reads the
  first world bit and Bob reads its tail. Their private signals distinguish different worlds,
  and their posterior disagreement tends to zero almost surely. Without reports their
  posteriors for the first bit differ by exactly `1/2` at every round.

## References

* M. P. Müller, *Law without law: from observer states to physics via algorithmic information
  theory*, Quantum 4, 301 (2020), §4.2, §5.1–5.4.
* M. P. Müller, *Algorithmic idealism: what should you believe to experience next?*,
  arXiv:2412.02826v2 (2025), §VI.B–D.
* R. J. Aumann, *Agreeing to disagree*, Ann. Statist. 4(6) (1976) 1236–1239; D. Blackwell and
  L. Dubins, *Merging of opinions with increasing information*, Ann. Math. Statist. 33 (1962);
  S. Aaronson, *The complexity of agreement*, STOC 2005.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open Nat.Partrec (Code)
open Encodable

namespace SOA.Embedded

open SOA.Solomonoff

/-! ### Computational ontological worlds (Müller Definition 4.5 & §5.1) -/

/-- A **computational ontological world** over state alphabet `Ω` (Müller, Definition 4.5 and
Assumption 5.1). `world` is a computable monotone machine generating a growing finite sequence of
world states `ω₀, ω₁, …` from fair-coin randomness; `alice` extracts Alice's growing observer
state from the world trajectory; `locateB` locates and extracts Bob's growing observer state from
the world trajectory. Neither `alice` nor `locateB` is required to grow forever on all world
branches. -/
structure OntologicalWorld (Ω : Type) [Primcodable Ω] where
  /-- The stochastic computational process generating the world history. -/
  world : MonoMachine Ω
  /-- Alice's perspective readout from finite world histories. -/
  alice : List Ω → List Bool
  /-- Alice's readout is monotone along growing world histories. -/
  alice_mono : ∀ u v : List Ω, u <+: v → alice u <+: alice v
  /-- Alice's readout is computable. -/
  alice_comp : Computable alice
  /-- Bob's observer-locator map extracting `Bob₃ʳᵈ`'s state from finite world histories. -/
  locateB : List Ω → List Bool
  /-- Bob's locator is monotone along growing world histories. -/
  locateB_mono : ∀ u v : List Ω, u <+: v → locateB u <+: locateB v
  /-- Bob's locator is computable. -/
  locateB_comp : Computable locateB

/-- A computation observed on a measurable event on which its output grows forever. -/
structure SurvivingReadout where
  machine : MonoMachine Bool
  event : Set Tape
  measurable_event : MeasurableSet event
  survives : ∀ ω ∈ event, machine.OutputsForever ω

namespace SurvivingReadout

variable (R : SurvivingReadout)

def ofMachine (T : MonoMachine Bool) : SurvivingReadout :=
  ⟨T, {ω | T.OutputsForever ω}, measurableSet_outputsForever T, fun _ h => h⟩

noncomputable def law : Measure Tape := (tapeMeasure[|R.event]).map R.machine.outSeq

theorem isProbabilityMeasure_law (h : tapeMeasure R.event ≠ 0) : IsProbabilityMeasure R.law := by
  let := cond_isProbabilityMeasure h
  exact (Measure.isProbabilityMeasure_map_iff (measurable_outSeq R.machine).aemeasurable).2 inferInstance

theorem inter_preimage_cyl (x : List Bool) :
    R.event ∩ R.machine.outSeq ⁻¹' cyl x = R.event ∩ Produces R.machine x := by
  ext ω
  apply and_congr_right
  intro hω
  obtain ⟨m, hm⟩ := R.survives ω hω x.length
  exact ⟨mem_produces_of_take_outSeq hm, take_outSeq_of_mem_produces⟩

theorem law_cyl (x : List Bool) :
    R.law (cyl x) = (tapeMeasure R.event)⁻¹ * tapeMeasure (R.event ∩ Produces R.machine x) := by
  rw [law, Measure.map_apply (measurable_outSeq _) (measurableSet_cyl x),
    cond_apply R.measurable_event, R.inter_preimage_cyl]

theorem mul_law_cyl_le_M (hSurv : tapeMeasure R.event ≠ 0) (x : List Bool) :
    tapeMeasure R.event * R.law (cyl x) ≤ M R.machine x := by
  rw [law_cyl, ← mul_assoc,
    ENNReal.mul_inv_cancel hSurv (measure_ne_top _ _), one_mul, M]
  exact measure_mono Set.inter_subset_right

theorem dominates_law_cyl {U : MonoMachine Bool} {w : List Bool}
    (hs : Simulates U R.machine w) (hSurv : tapeMeasure R.event ≠ 0) (x : List Bool) :
    2⁻¹ ^ w.length * tapeMeasure R.event * R.law (cyl x) ≤ M U x := by
  calc 2⁻¹ ^ w.length * tapeMeasure R.event * R.law (cyl x)
      = 2⁻¹ ^ w.length * (tapeMeasure R.event * R.law (cyl x)) := mul_assoc _ _ _
    _ ≤ 2⁻¹ ^ w.length * M R.machine x :=
      mul_le_mul_right (R.mul_law_cyl_le_M hSurv x) _
    _ ≤ M U x := hs.dominates x

theorem toReal_dominates_law {U : MonoMachine Bool} {w : List Bool}
    (hs : Simulates U R.machine w) (hSurv : tapeMeasure R.event ≠ 0) (x : List Bool) :
    ((2⁻¹ : ℝ) ^ w.length * tapeMeasure.real R.event) * prefixMass R.law x ≤
      (M U x).toReal := by
  have := R.isProbabilityMeasure_law hSurv
  have h := ENNReal.toReal_mono (M_ne_top U x) (R.dominates_law_cyl hs hSurv x)
  simpa [prefixMass_eq, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv] using h

theorem smul_law_le_algPriorMeasure {U : MonoMachine Bool} (hU : Universal U)
    {w : List Bool} (hs : Simulates U R.machine w) (hSurv : tapeMeasure R.event ≠ 0) :
    (2⁻¹ ^ w.length * tapeMeasure R.event) • R.law ≤ algPriorMeasure U := by
  have := R.isProbabilityMeasure_law hSurv
  refine smul_le_of_cyl_le (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) fun x => ?_
  rw [hU.algPriorMeasure_cyl]
  exact (R.dominates_law_cyl hs hSurv x).trans (M_le_algPrior U x)

theorem law_absolutelyContinuous {U : MonoMachine Bool} (hU : Universal U)
    (hSurv : tapeMeasure R.event ≠ 0) :
    R.law ≪ algPriorMeasure U := by
  obtain ⟨w, hw⟩ := hU R.machine
  have hc : (2⁻¹ : ℝ≥0∞) ^ w.length * tapeMeasure R.event ≠ 0 :=
    mul_ne_zero (by simp) hSurv
  exact (Measure.absolutelyContinuous_smul hc).trans
    (Measure.absolutelyContinuous_of_le (R.smul_law_le_algPriorMeasure hU hw hSurv))

/-- On survival the simulated law merges with both universal predictions. The prior itself
assigns at least the simulation weight times the survival probability to these trajectories. -/
theorem emergence {U : MonoMachine Bool} (hU : Universal U)
    {w : List Bool} (hs : Simulates U R.machine w) (hSurv : tapeMeasure R.event ≠ 0) :
    (∀ᵐ z ∂R.law,
      MergesAlong (fun x => (M U x).toReal) (prefixMass R.law) z ∧
      MergesAlong (fun x => (algPrior U x).toReal) (prefixMass R.law) z ∧
      Tendsto (fun n => condVariation R.law (algPriorMeasure U) (z.take n))
        atTop (𝓝 0)) ∧
    (∃ S : Set Tape, MeasurableSet S ∧
      2⁻¹ ^ w.length * tapeMeasure R.event ≤ algPriorMeasure U S ∧
      ∀ z ∈ S,
        MergesAlong (fun x => (M U x).toReal) (prefixMass R.law) z ∧
        MergesAlong (fun x => (algPrior U x).toReal) (prefixMass R.law) z ∧
        Tendsto (fun n => condVariation R.law (algPriorMeasure U) (z.take n))
          atTop (𝓝 0)) := by
  have := R.isProbabilityMeasure_law hSurv
  have hSpos : 0 < tapeMeasure.real R.event :=
    ENNReal.toReal_pos hSurv (measure_ne_top _ _)
  have hc : 0 < (2⁻¹ : ℝ) ^ w.length * tapeMeasure.real R.event :=
    mul_pos (by positivity) hSpos
  have hdomM : ∀ x, ((2⁻¹ : ℝ) ^ w.length * tapeMeasure.real R.event) *
      prefixMass R.law x ≤ (M U x).toReal :=
    R.toReal_dominates_law hs hSurv
  have hdomP : ∀ x, ((2⁻¹ : ℝ) ^ w.length * tapeMeasure.real R.event) *
      prefixMass R.law x ≤ (algPrior U x).toReal :=
    fun x => (hdomM x).trans (toReal_M_le_algPrior U x)
  have hmM := ae_mergesAlong (isBitSemimeasure_M U) hc hdomM
  have hmP := ae_mergesAlong (isBitSemimeasure_algPrior U) hc hdomP
  have htv := ae_tendsto_condVariation (R.law_absolutelyContinuous hU hSurv)
  have hae := hmM.and (hmP.and htv)
  refine ⟨hae, ?_⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Nᶜ, hNm.compl, ?_, fun z hz => not_not.1 fun h => hz (hN h)⟩
  have h1 : R.law Nᶜ = 1 := by
    rw [measure_compl hNm (measure_ne_top _ _), hN0, measure_univ, tsub_zero]
  have hle := R.smul_law_le_algPriorMeasure hU hs hSurv Nᶜ
  rwa [smul_apply, smul_eq_mul, h1, mul_one] at hle

theorem ae_on_event {P : Tape → Prop} (h : ∀ᵐ z ∂R.law, P z) :
    ∀ᵐ ω ∂tapeMeasure, ω ∈ R.event → P (R.machine.outSeq ω) := by
  have hp := ae_of_ae_map (measurable_outSeq R.machine).aemeasurable h
  rw [ae_iff, cond_apply R.measurable_event, mul_eq_zero] at hp
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (hp.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)))
  simpa only [Set.mem_ofPred_eq, not_imp, Set.mem_inter_iff] using hω

theorem ae_merging_on_event {U : MonoMachine Bool} (hU : Universal U) (h : tapeMeasure R.event ≠ 0) :
    ∀ᵐ ω ∂tapeMeasure, ω ∈ R.event →
      MergesAlong (fun x => (algPrior U x).toReal) (prefixMass R.law) (R.machine.outSeq ω) ∧
      Tendsto (fun n => condVariation R.law (algPriorMeasure U) ((R.machine.outSeq ω).take n))
        atTop (𝓝 0) := by
  obtain ⟨w, hw⟩ := hU R.machine
  exact R.ae_on_event ((R.emergence hU hw h).1.mono fun _ hz => hz.2)

end SurvivingReadout

namespace OntologicalWorld

variable {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω)

/-- Alice's induced third-person monotone machine `alice ∘ world.run`. -/
def aliceMachine : MonoMachine Bool where
  run p := O.alice (O.world.run p)
  mono p q hpq := O.alice_mono _ _ (O.world.mono p q hpq)
  comp := O.alice_comp.comp O.world.comp

@[simp]
theorem aliceMachine_run (p : List Bool) : O.aliceMachine.run p = O.alice (O.world.run p) := rfl

/-- Bob's induced third-person monotone machine `locateB ∘ world.run`. -/
def bobMachine : MonoMachine Bool where
  run p := O.locateB (O.world.run p)
  mono p q hpq := O.locateB_mono _ _ (O.world.mono p q hpq)
  comp := O.locateB_comp.comp O.world.comp

@[simp]
theorem bobMachine_run (p : List Bool) : O.bobMachine.run p = O.locateB (O.world.run p) := rfl

/-- World trajectories along which Alice's observer state grows without bound. -/
def SurvivesA : Set Tape := {ω | O.aliceMachine.OutputsForever ω}

/-- World trajectories along which Bob's located observer state grows without bound. -/
def SurvivesB : Set Tape := {ω | O.bobMachine.OutputsForever ω}

@[simp]
theorem mem_survivesA {ω : Tape} : ω ∈ O.SurvivesA ↔ O.aliceMachine.OutputsForever ω := Iff.rfl

@[simp]
theorem mem_survivesB {ω : Tape} : ω ∈ O.SurvivesB ↔ O.bobMachine.OutputsForever ω := Iff.rfl

theorem measurableSet_survivesA : MeasurableSet O.SurvivesA :=
  measurableSet_outputsForever O.aliceMachine

theorem measurableSet_survivesB : MeasurableSet O.SurvivesB :=
  measurableSet_outputsForever O.bobMachine

/-- Alice's third-person conditional stream law on `Tape`, conditioned on `O.SurvivesA`. -/
noncomputable def aliceThirdPersonLaw : Measure Tape :=
  (SurvivingReadout.ofMachine O.aliceMachine).law

/-- **Bob's third-person conditional stream law `P₃ʳᵈ`** on `Tape`: the distribution of Bob's
infinite observer stream `O.bobMachine.outSeq ω` conditioned on the positive-probability world
event `O.SurvivesB` where Bob's memory grows forever. -/
noncomputable def thirdPersonLaw : Measure Tape :=
  (SurvivingReadout.ofMachine O.bobMachine).law

theorem isProbabilityMeasure_thirdPersonLaw (hSurv : tapeMeasure O.SurvivesB ≠ 0) :
    IsProbabilityMeasure O.thirdPersonLaw :=
  (SurvivingReadout.ofMachine O.bobMachine).isProbabilityMeasure_law hSurv

theorem thirdPersonLaw_cyl (x : List Bool) :
    O.thirdPersonLaw (cyl x) =
      (tapeMeasure O.SurvivesB)⁻¹ * tapeMeasure (O.SurvivesB ∩ Produces O.bobMachine x) :=
  (SurvivingReadout.ofMachine O.bobMachine).law_cyl x

/-- When Bob survives almost everywhere (`tapeMeasure O.SurvivesB = 1`, Müller's Assumption 5.1),
`O.thirdPersonLaw` coincides with the unconditional machine law `O.bobMachine.law`. -/
theorem thirdPersonLaw_eq_law_of_survives_ae (h1 : tapeMeasure O.SurvivesB = 1) :
    O.thirdPersonLaw = O.bobMachine.law := by
  have hc0 : tapeMeasure O.SurvivesBᶜ = 0 := by
    rw [measure_compl O.measurableSet_survivesB (measure_ne_top _ _), h1, measure_univ, tsub_self]
  have hcond : tapeMeasure[|O.SurvivesB] = tapeMeasure := by
    ext S hS
    rw [cond_apply O.measurableSet_survivesB, h1, inv_one, one_mul, Set.inter_comm]
    have hdiff : tapeMeasure (S \ O.SurvivesB) = 0 :=
      measure_mono_null (fun _ hx => hx.2) hc0
    have := measure_inter_add_sdiff S O.measurableSet_survivesB (μ := tapeMeasure)
    rw [hdiff, add_zero] at this
    exact this
  change (tapeMeasure[|O.SurvivesB]).map O.bobMachine.outSeq = _
  rw [hcond, MonoMachine.law]

/-! ### Dominance and Multi-Observer Theorem 5.2 -/

theorem ae_emergent_objective_reality {U : MonoMachine Bool} (hU : Universal U)
    {w : List Bool} (hs : Simulates U O.bobMachine w) (hSurv : tapeMeasure O.SurvivesB ≠ 0) :
    (∀ᵐ z ∂O.thirdPersonLaw,
      MergesAlong (fun x => (M U x).toReal) (prefixMass O.thirdPersonLaw) z ∧
      MergesAlong (fun x => (algPrior U x).toReal) (prefixMass O.thirdPersonLaw) z ∧
      Tendsto (fun n => condVariation O.thirdPersonLaw (algPriorMeasure U) (z.take n))
        atTop (𝓝 0)) ∧
    (∃ S : Set Tape, MeasurableSet S ∧
      2⁻¹ ^ w.length * tapeMeasure O.SurvivesB ≤ algPriorMeasure U S ∧
      ∀ z ∈ S,
        MergesAlong (fun x => (M U x).toReal) (prefixMass O.thirdPersonLaw) z ∧
        MergesAlong (fun x => (algPrior U x).toReal) (prefixMass O.thirdPersonLaw) z ∧
        Tendsto (fun n => condVariation O.thirdPersonLaw (algPriorMeasure U) (z.take n))
          atTop (𝓝 0)) := (SurvivingReadout.ofMachine O.bobMachine).emergence hU hs hSurv

/-- **Joint World Sharing (`ae_joint_world_sharing`)**: on `tapeMeasure`-almost every world
trajectory `ω ∈ O.SurvivesA ∩ O.SurvivesB` (assuming both survival events have positive measure),
Alice's first-person universal prior along `O.aliceMachine.outSeq ω` merges with
`O.aliceThirdPersonLaw` AND Bob's first-person universal prior along `O.bobMachine.outSeq ω`
merges with `O.thirdPersonLaw` simultaneously on the same world trajectory `ω`. -/
theorem ae_joint_world_sharing {U_A U_B : MonoMachine Bool} (hA : Universal U_A) (hB : Universal U_B)
    (hSurvA : tapeMeasure O.SurvivesA ≠ 0) (hSurvB : tapeMeasure O.SurvivesB ≠ 0) :
    ∀ᵐ ω ∂tapeMeasure, ω ∈ O.SurvivesA ∩ O.SurvivesB →
      (MergesAlong (fun x => (algPrior U_A x).toReal)
        (prefixMass O.aliceThirdPersonLaw) (O.aliceMachine.outSeq ω) ∧
       Tendsto (fun n => condVariation O.aliceThirdPersonLaw (algPriorMeasure U_A)
        ((O.aliceMachine.outSeq ω).take n)) atTop (𝓝 0)) ∧
      (MergesAlong (fun x => (algPrior U_B x).toReal)
        (prefixMass O.thirdPersonLaw) (O.bobMachine.outSeq ω) ∧
       Tendsto (fun n => condVariation O.thirdPersonLaw (algPriorMeasure U_B)
        ((O.bobMachine.outSeq ω).take n)) atTop (𝓝 0)) := by
  filter_upwards [(SurvivingReadout.ofMachine O.aliceMachine).ae_merging_on_event hA hSurvA,
    (SurvivingReadout.ofMachine O.bobMachine).ae_merging_on_event hB hSurvB] with ω h₁ h₂ hω
  exact ⟨h₁ hω.1, h₂ hω.2⟩

end OntologicalWorld

/-! ### World + Locator Complexity Subadditivity (`K(W, locateB) ≤ K(W) + KP(locateB) + O(1)`) -/

section WorldLocatorAdapter

variable {Ω : Type} [Primcodable Ω]

/-- Evaluate locator code `cB` for `|r|` steps on `U_Ω.run (r.take (unpair |r|).1)`. -/
private def locatorCand (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) : Option (List Bool) :=
  (Code.evaln r.length cB (encode (U_Ω.run (r.take r.length.unpair.1)))).bind
    (decode (α := List Bool))

/-- Monotonically adopt a new locator output only if it extends `out`. -/
private def locatorSimStep (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) (out : List Bool) :
    List Bool :=
  Option.casesOn (locatorCand U_Ω cB r) out fun y =>
    bif (decide (y.take out.length = out) && decide (out.length ≤ y.length)) then y else out

/-- Run `locatorSimStep` on prefixes `r.take 1, …, r.take k`. -/
private def locatorStreamAux (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => locatorSimStep U_Ω cB (r.take (k + 1)) (locatorStreamAux U_Ω cB r k)

/-- Run `locatorStreamAux` across all prefixes of `r`. -/
private def locatorStream (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) : List Bool :=
  locatorStreamAux U_Ω cB r r.length

/-- Adapter run function: first decode a locator `Code` from `p` via `V`, then stream
`locatorStream U_Ω cB` on the remaining bits `p.drop (V.idx p)`. -/
private noncomputable def adapterRun (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) (p : List Bool) :
    List Bool :=
  match V.cand p (V.idx p) with
  | none => []
  | some cB => locatorStream U_Ω cB (p.drop (V.idx p))

private theorem locatorSimStep_extends (U_Ω : MonoMachine Ω) (cB : Code) (r out : List Bool) :
    out <+: locatorSimStep U_Ω cB r out := by
  unfold locatorSimStep
  rcases locatorCand U_Ω cB r with - | y
  · exact List.prefix_rfl
  · dsimp only
    rcases h : (decide (y.take out.length = out) && decide (out.length ≤ y.length)) with _ | _
    · exact List.prefix_rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← h.1]
      exact List.take_prefix _ _

private theorem locatorStreamAux_mono (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) {k m : ℕ}
    (hkm : k ≤ m) : locatorStreamAux U_Ω cB r k <+: locatorStreamAux U_Ω cB r m := by
  induction m, hkm using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (locatorSimStep_extends U_Ω cB _ _)

private theorem locatorStreamAux_append (U_Ω : MonoMachine Ω) (cB : Code) (r t : List Bool) :
    ∀ {k : ℕ}, k ≤ r.length → locatorStreamAux U_Ω cB (r ++ t) k = locatorStreamAux U_Ω cB r k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [locatorStreamAux, List.take_append_of_le_length hk,
      locatorStreamAux_append U_Ω cB r t (Nat.le_of_succ_le hk)]

private theorem locatorStream_mono (U_Ω : MonoMachine Ω) (cB : Code) {r r' : List Bool} (h : r <+: r') :
    locatorStream U_Ω cB r <+: locatorStream U_Ω cB r' := by
  obtain ⟨t, rfl⟩ := h
  unfold locatorStream
  rw [← locatorStreamAux_append U_Ω cB r t le_rfl, List.length_append]
  exact locatorStreamAux_mono U_Ω cB (r ++ t) (Nat.le_add_right _ _)

private theorem locatorStream_concat (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) (b : Bool) :
    locatorStream U_Ω cB (r ++ [b]) =
      locatorSimStep U_Ω cB (r ++ [b]) (locatorStream U_Ω cB r) := by
  unfold locatorStream
  have hlen : (r ++ [b]).length = r.length + 1 := by simp
  rw [hlen, locatorStreamAux, ← hlen, List.take_length,
    locatorStreamAux_append U_Ω cB r [b] le_rfl]

private theorem adapterRun_mono (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) (p p' : List Bool)
    (hpp : p <+: p') : adapterRun U_Ω V p <+: adapterRun U_Ω V p' := by
  unfold adapterRun
  rcases h : V.cand p (V.idx p) with - | cB
  · exact List.nil_prefix
  · have hj : V.idx p ≤ p.length := Nat.findGreatest_le _
    have hcand' : V.cand p' (V.idx p) = some cB := V.cand_mono hj hpp h
    have hidx := V.idx_eq_of_cand (hj.trans hpp.length_le) hcand'
    have hcand'' : V.cand p' (V.idx p') = some cB := hidx ▸ hcand'
    rw [hcand'', hidx]
    obtain ⟨t, rfl⟩ := hpp
    rw [List.drop_append_of_le_length hj]
    exact locatorStream_mono U_Ω cB (List.prefix_append _ _)

private theorem locatorCand_computable (U_Ω : MonoMachine Ω) :
    Computable₂ (locatorCand U_Ω) := by
  computable_tac [U_Ω.comp]

private theorem locatorSimStep_computable (U_Ω : MonoMachine Ω) :
    Computable fun a : Code × List Bool × List Bool =>
      locatorSimStep U_Ω a.1 a.2.1 a.2.2 := by
  computable_tac [locatorCand_computable U_Ω]

private theorem locatorStream_computable (U_Ω : MonoMachine Ω) :
    Computable₂ (locatorStream U_Ω) := by
  have hstep : Computable₂ fun (a : Code × List Bool) (s : ℕ × List Bool) =>
      locatorSimStep U_Ω a.1 (a.2.take (s.1 + 1)) s.2 := by
    computable_tac [locatorSimStep_computable U_Ω]
  have hrec : Computable fun a : Code × List Bool =>
      Nat.rec (motive := fun _ => List Bool) []
        (fun k acc => locatorSimStep U_Ω a.1 (a.2.take (k + 1)) acc) a.2.length :=
    Computable.nat_rec (Computable.list_length.comp Computable.snd) (Computable.const []) hstep
  refine (hrec.of_eq (g := fun p : Code × List Bool => locatorStream U_Ω p.1 p.2)
    fun ⟨a, b⟩ => ?_).to₂
  dsimp only
  suffices ∀ k, Nat.rec (motive := fun _ => List Bool) []
      (fun k acc => locatorSimStep U_Ω a (b.take (k + 1)) acc) k = locatorStreamAux U_Ω a b k from
    this b.length
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [locatorStreamAux, ← ih]

private theorem adapterRun_computable (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) :
    Computable (adapterRun U_Ω V) := by
  computable_tac [V.cand_primrec, locatorStream_computable U_Ω]

/-- Universal adapter machine combining a `PrefixMachine Code` for locator programs with a
monotone world machine `U_Ω`. -/
noncomputable def worldLocatorAdapter (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) :
    MonoMachine Bool where
  run := adapterRun U_Ω V
  mono := adapterRun_mono U_Ω V
  comp := adapterRun_computable U_Ω V

@[simp]
theorem worldLocatorAdapter_run (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) (p : List Bool) :
    (worldLocatorAdapter U_Ω V).run p = adapterRun U_Ω V p := rfl

private theorem locatorCand_sound {U_Ω : MonoMachine Ω} {f : List Ω → List Bool} {cB : Code}
    (hcB : ∀ u : List Ω, cB.eval (encode u) = Part.some (encode (f u))) {r y : List Bool}
    (h : locatorCand U_Ω cB r = some y) :
    y = f (U_Ω.run (r.take r.length.unpair.1)) := by
  unfold locatorCand at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, hy⟩ := h
  have hs := Code.evaln_sound hv
  rw [hcB, Part.mem_some_iff] at hs
  subst hs
  rw [encodek] at hy
  exact (Option.some_injective _ hy).symm

private theorem locatorStream_prefix {U_Ω : MonoMachine Ω} {O : OntologicalWorld Ω} {cB : Code}
    (hcB : ∀ u : List Ω, cB.eval (encode u) = Part.some (encode (O.locateB u))) (r : List Bool) :
    locatorStream U_Ω cB r <+: O.locateB (U_Ω.run r) := by
  induction r using List.reverseRecOn with
  | nil => exact List.nil_prefix
  | append_singleton r b ih =>
    rw [locatorStream_concat]
    have hw : O.locateB (U_Ω.run r) <+: O.locateB (U_Ω.run (r ++ [b])) :=
      O.locateB_mono _ _ (U_Ω.mono _ _ (List.prefix_append _ _))
    unfold locatorSimStep
    rcases hcand : locatorCand U_Ω cB (r ++ [b]) with - | y
    · exact ih.trans hw
    · dsimp only
      rcases hcond : (decide (y.take (locatorStream U_Ω cB r).length = locatorStream U_Ω cB r) &&
          decide ((locatorStream U_Ω cB r).length ≤ y.length)) with _ | _
      · exact ih.trans hw
      · rw [Bool.cond_true, locatorCand_sound hcB hcand]
        exact O.locateB_mono _ _ (U_Ω.mono _ _ (List.take_prefix _ _))

private theorem locatorStream_complete {U_Ω : MonoMachine Ω} {O : OntologicalWorld Ω} {cB : Code}
    (hcB : ∀ u : List Ω, cB.eval (encode u) = Part.some (encode (O.locateB u)))
    (θ : Tape) (a : ℕ) :
    ∃ m, O.locateB (U_Ω.run (θ.take a)) <+: locatorStream U_Ω cB (θ.take m) := by
  have hmem : encode (O.locateB (U_Ω.run (θ.take a))) ∈
      cB.eval (encode (U_Ω.run (θ.take a))) := by
    rw [hcB, Part.mem_some_iff]
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  have hsm : s + 1 ≤ Nat.pair a (s + 1) := Nat.right_le_pair _ _
  obtain ⟨m', hm⟩ : ∃ m', Nat.pair a (s + 1) = m' + 1 := ⟨Nat.pair a (s + 1) - 1, by omega⟩
  have ham : a ≤ m' + 1 := hm ▸ Nat.left_le_pair _ _
  refine ⟨m' + 1, ?_⟩
  rw [Tape.take_succ, locatorStream_concat]
  have hlen : (θ.take m' ++ [θ m']).length = m' + 1 := by simp [Tape.length_take]
  have hun : (m' + 1).unpair.1 = a := by rw [← hm, Nat.unpair_pair]
  have hq : (θ.take m' ++ [θ m']).take a = θ.take a := by
    rw [← Tape.take_succ, Tape.take_take θ ham]
  have hy : locatorCand U_Ω cB (θ.take m' ++ [θ m']) =
      some (O.locateB (U_Ω.run (θ.take a))) := by
    rw [locatorCand, hlen, hun, hq, Option.bind_eq_some_iff]
    exact ⟨_, Code.evaln_mono (by omega) hs, encodek _⟩
  unfold locatorSimStep
  rw [hy]
  dsimp only
  rcases h : (decide ((O.locateB (U_Ω.run (θ.take a))).take (locatorStream U_Ω cB (θ.take m')).length =
        locatorStream U_Ω cB (θ.take m')) &&
      decide ((locatorStream U_Ω cB (θ.take m')).length ≤
        (O.locateB (U_Ω.run (θ.take a))).length)) with _ | _
  · have h1 : locatorStream U_Ω cB (θ.take m') <+: O.locateB (U_Ω.run (θ.take (m' + 1))) :=
      (locatorStream_prefix hcB _).trans
        (O.locateB_mono _ _ (U_Ω.mono _ _ (Tape.take_prefix_take θ (Nat.le_succ m'))))
    have h2 : O.locateB (U_Ω.run (θ.take a)) <+: O.locateB (U_Ω.run (θ.take (m' + 1))) :=
      O.locateB_mono _ _ (U_Ω.mono _ _ (Tape.take_prefix_take θ ham))
    rcases le_total (locatorStream U_Ω cB (θ.take m')).length
      (O.locateB (U_Ω.run (θ.take a))).length with hl | hl
    · exfalso
      have hpre := List.prefix_of_prefix_length_le h1 h2 hl
      have heq := (List.prefix_iff_eq_take.1 hpre).symm
      simp [heq, hl] at h
    · rw [Bool.cond_false]
      exact List.prefix_of_prefix_length_le h2 h1 hl
  · exact List.prefix_rfl

/-- `worldLocatorAdapter U_Ω V` simulates `O.bobMachine` after `q ++ wW`, whenever `q` is a
`V`-program for a code `cB` of `O.locateB` and `U_Ω` simulates `O.world` after `wW`. -/
theorem worldLocatorAdapter_simulates {U_Ω : MonoMachine Ω} {V : PrefixMachine Code}
    {O : OntologicalWorld Ω} {cB : Code} {q wW : List Bool} (hq : cB ∈ V.run q)
    (hcB : ∀ u : List Ω, cB.eval (encode u) = Part.some (encode (O.locateB u)))
    (hwW : Simulates U_Ω O.world wW) :
    Simulates (worldLocatorAdapter U_Ω V) O.bobMachine (q ++ wW) := by
  have hcode : encode cB ∈ Code.eval V.code (encode q) := by
    rw [V.eval_code]
    exact Part.mem_map _ hq
  obtain ⟨s₀, hs₀⟩ := Code.evaln_complete.1 hcode
  intro ω h
  rw [Tape.prepend_append]
  set θ := Tape.prepend wW ω
  have hcand_at : ∀ N, max s₀ q.length ≤ N →
      V.cand ((Tape.prepend q θ).take N) q.length = some cB := by
    intro N hN
    have hlen : ((Tape.prepend q θ).take N).length = N := Tape.length_take _ _
    have htake : ((Tape.prepend q θ).take N).take q.length = q := by
      rw [Tape.take_take _ ((le_max_right _ _).trans hN), Tape.take_prepend]
    rw [PrefixMachine.cand, hlen, htake, Option.bind_eq_some_iff]
    exact ⟨_, Code.evaln_mono ((le_max_left _ _).trans hN) hs₀, encodek _⟩
  have hadapt_at : ∀ m, s₀ ≤ m →
      (worldLocatorAdapter U_Ω V).run ((Tape.prepend q θ).take (q.length + m)) =
        locatorStream U_Ω cB (θ.take m) := by
    intro m hm
    have hN : max s₀ q.length ≤ q.length + m := max_le (by omega) (Nat.le_add_right _ _)
    have hc := hcand_at (q.length + m) hN
    have hj : q.length ≤ ((Tape.prepend q θ).take (q.length + m)).length := by
      rw [Tape.length_take]
      exact Nat.le_add_right _ _
    have hidx := V.idx_eq_of_cand hj hc
    rw [worldLocatorAdapter_run, adapterRun, hidx, hc, Tape.take_prepend_add, List.drop_left]
  constructor
  · rintro ⟨n, hn⟩
    have hle : n ≤ q.length + max n s₀ := by omega
    have hn' := hn.trans ((worldLocatorAdapter U_Ω V).mono _ _
      (Tape.take_prefix_take _ hle))
    rw [hadapt_at (max n s₀) (le_max_right _ _)] at hn'
    have hloc := hn'.trans (locatorStream_prefix hcB (θ.take (max n s₀)))
    obtain ⟨k, hk⟩ := (hwW ω (U_Ω.run (θ.take (max n s₀)))).1 ⟨max n s₀, List.prefix_rfl⟩
    exact ⟨k, hloc.trans (O.locateB_mono _ _ hk)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := (hwW ω (O.world.run (ω.take k))).2 ⟨k, List.prefix_rfl⟩
    obtain ⟨m, hm⟩ := locatorStream_complete hcB θ a
    refine ⟨q.length + max m s₀, ?_⟩
    rw [hadapt_at (max m s₀) (le_max_right _ _)]
    exact (hk.trans (O.locateB_mono _ _ ha)).trans
      (hm.trans (locatorStream_mono U_Ω cB (Tape.take_prefix_take θ (le_max_left _ _))))

/-- **World + Locator Complexity Subadditivity (`exists_simulates_bobMachine_le`)**.
For any universal `U : MonoMachine Bool`, world machine `U_Ω : MonoMachine Ω`, and prefix machine
`V : PrefixMachine Code`, there is a machine constant `C : ℕ` independent of the ontological world
such that whenever `U_Ω` simulates `O.world` with program `wW` and `cB : Code` computes `O.locateB`,
`U` simulates `O.bobMachine` with a program `w` satisfying
`(w.length : ℕ∞) ≤ wW.length + V.KP cB + C`. -/
theorem OntologicalWorld.exists_simulates_bobMachine_le {U : MonoMachine Bool} (hU : Universal U)
    (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) :
    ∃ C : ℕ, ∀ (O : OntologicalWorld Ω) (wW : List Bool) (cB : Code),
      Simulates U_Ω O.world wW →
      (∀ u : List Ω, cB.eval (encode u) = Part.some (encode (O.locateB u))) →
      ∃ w : List Bool, Simulates U O.bobMachine w ∧
        (w.length : ℕ∞) ≤ (wW.length : ℕ∞) + V.KP cB + C := by
  obtain ⟨c₀, hc₀⟩ := hU (worldLocatorAdapter U_Ω V)
  refine ⟨c₀.length, fun O wW cB hwW hcB => ?_⟩
  by_cases hKP : V.KP cB = ⊤
  · obtain ⟨w, hw⟩ := hU O.bobMachine
    exact ⟨w, hw, by simp [hKP]⟩
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hKP
  refine ⟨c₀ ++ (q ++ wW), Simulates.trans hc₀ (worldLocatorAdapter_simulates hq hcB hwW), ?_⟩
  simp only [List.length_append]
  push_cast
  rw [hql]
  exact le_of_eq (by ac_rfl)

end WorldLocatorAdapter

/-! ### Observation 5.3: Probabilistic Changelings / Zombies (`K(x) ≪ K(W, locateB)`) -/

section ProbabilisticZombies

/-- Uniform changeling machine: decode a finite observer state `x` from `V : PrefixMachine (List Bool)`
and immediately append the deviant continuation bit `b`. -/
noncomputable def changelingMachine (V : PrefixMachine (List Bool)) (b : Bool) :
    MonoMachine Bool where
  run p := Option.casesOn (V.toMono.run p).head? [] fun x => x ++ [b]
  mono p p' hpp := by
    have hm : V.toMonoRun p <+: V.toMonoRun p' := V.toMono.mono p p' hpp
    change Option.casesOn (V.toMonoRun p).head? [] _ <+:
      Option.casesOn (V.toMonoRun p').head? [] _
    unfold PrefixMachine.toMonoRun at hm ⊢
    rcases hc : V.cand p (V.idx p) with - | x
    · exact List.nil_prefix
    · rw [hc] at hm
      rcases hc' : V.cand p' (V.idx p') with - | x'
      · rw [hc'] at hm
        simp at hm
      · rw [hc'] at hm
        obtain rfl : x = x' := by simpa using hm
        exact List.prefix_rfl
  comp := by computable_tac [V.toMono.comp]

/-- Every `V`-code for `x` contributes at least `2^{-|q|}` to `M (changelingMachine V b) (x ++ [b])`. -/
theorem twoPowNeg_KP_le_M_changelingMachine (V : PrefixMachine (List Bool)) (x : List Bool)
    (b : Bool) : twoPowNeg (V.KP x) ≤ M (changelingMachine V b) (x ++ [b]) := by
  by_cases hK : V.KP x = ⊤
  · rw [hK, twoPowNeg_top]
    exact zero_le
  · obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
    have hdesc : Describes (changelingMachine V b) q (x ++ [b]) := by
      intro ω hω
      obtain ⟨n, hn⟩ := V.describes_toMono hq ω hω
      refine ⟨n, ?_⟩
      change [x] <+: V.toMonoRun (ω.take n) at hn
      unfold PrefixMachine.toMonoRun at hn
      rcases hc : V.cand (ω.take n) (V.idx (ω.take n)) with - | x'
      · rw [hc] at hn
        simp at hn
      · rw [hc] at hn
        obtain rfl : x = x' := by simpa using hn
        change x ++ [b] <+: Option.casesOn (V.toMonoRun (ω.take n)).head? [] _
        unfold PrefixMachine.toMonoRun
        rw [hc]
        exact List.prefix_rfl
    calc twoPowNeg (V.KP x) = twoPowNeg (q.length : ℕ∞) := by rw [hql]
      _ ≤ twoPowNeg (Km (changelingMachine V b) (x ++ [b])) :=
        twoPowNeg_antitone (Km_le_of_describes hdesc)
      _ ≤ M (changelingMachine V b) (x ++ [b]) := twoPowNeg_Km_le_M _ _

/-- Müller's Observation 5.3. Dividing the changeling mass by the mass of the
observed history sharpens the bound for unlikely histories. -/
theorem probabilistic_zombie_ratio {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ x b, 2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ SOA.Solomonoff.cond U x [b] := by
  choose w hw using fun b => hU (changelingMachine V b)
  refine ⟨max (w false).length (w true).length, fun x b => ENNReal.div_le_div_right ?_ _⟩
  have hb : (w b).length ≤ max (w false).length (w true).length := by
    cases b <;> simp
  exact ((mul_le_mul_left (pow_le_pow_right_of_le_one' (by norm_num) hb) _).trans
    (mul_le_mul_right (twoPowNeg_KP_le_M_changelingMachine V x b) _)).trans ((hw b).dominates _)

/-- **Observation 5.3a: Universal Changeling Lower Bound (`probabilistic_zombie_lower_bound`)**.
For every universal machine `U : MonoMachine Bool` and prefix machine `V : PrefixMachine (List Bool)`,
there is a constant `c : ℕ` (depending ONLY on `U` and `V`, completely independent of any external
world `O`) such that for every observer state `x : List Bool` and every continuation bit `b : Bool`:
`2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ SOA.Solomonoff.cond U x [b]` and
`2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ normCond U x b`.
In particular, if an ontological world `O` forbids `b` after `x`
(`O.thirdPersonLaw[|cyl x] (cyl (x ++ [b])) = 0`), Bob's conditional total-variation divergence
from `O.thirdPersonLaw` at state `x` is at least `(2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal / (M U x).toReal`. -/
theorem probabilistic_zombie_lower_bound {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ (x : List Bool) (b : Bool),
      2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ SOA.Solomonoff.cond U x [b] ∧
      2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ normCond U x b ∧
      ∀ {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω),
        O.thirdPersonLaw[|cyl x] (cyl (x ++ [b])) = 0 →
        (2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal / (M U x).toReal ≤
          condVariation O.thirdPersonLaw (algPriorMeasure U) x := by
  obtain ⟨c, hc⟩ := probabilistic_zombie_ratio hU V
  refine ⟨c, fun x b => ?_⟩
  have hcond : 2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ SOA.Solomonoff.cond U x [b] := hc x b
  have hnorm : 2⁻¹ ^ c * twoPowNeg (V.KP x) / M U x ≤ normCond U x b :=
    hcond.trans (cond_singleton_le_normCond U x b)
  refine ⟨hcond, hnorm, fun O hzero => ?_⟩
  have htv := abs_cond_sub_le_condVariation (P := O.thirdPersonLaw) (Q := algPriorMeasure U)
    (x := x) (measurableSet_cyl (x ++ [b]))
  have hP0 : O.thirdPersonLaw[|cyl x].real (cyl (x ++ [b])) = 0 := by
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hQ : (algPriorMeasure U)[|cyl x].real (cyl (x ++ [b])) = (normCond U x b).toReal := by
    rw [measureReal_def, algPriorMeasure_cond_cyl_singleton hU x b]
  rw [hP0, hQ, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] at htv
  have hreal := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (normCond_le_one U x b)) hnorm
  simpa [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using hreal.trans htv

/-- **Complexity Necessary Condition for Objective Reality (`complexity_lower_bound_of_agreement`)**.
If an ontological world `O` forbids a bit `b` at observer state `x` and `condVariation` between
`O.thirdPersonLaw` and `algPriorMeasure U` at `x` is at most `ε`, then `x`'s prefix complexity
must be large enough that `(2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal / (M U x).toReal ≤ ε`. -/
theorem complexity_lower_bound_of_agreement {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω) (x : List Bool) (b : Bool)
      (ε : ℝ),
      O.thirdPersonLaw[|cyl x] (cyl (x ++ [b])) = 0 →
      condVariation O.thirdPersonLaw (algPriorMeasure U) x ≤ ε →
      (2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal / (M U x).toReal ≤ ε := by
  obtain ⟨c, hc⟩ := probabilistic_zombie_lower_bound hU V
  exact ⟨c, fun O x b ε h0 hε => ((hc x b).2.2 O h0).trans hε⟩

/-- Deterministic ontological world emitting a finite prefix `pref` followed by infinite `true`s. -/
def prefixThenTrueWorld (pref : List Bool) : OntologicalWorld Bool where
  world :=
    { run := fun p => pref ++ p.map fun _ => true
      mono := fun p q hpq => by
        obtain ⟨t, rfl⟩ := hpq
        rw [List.map_append, ← List.append_assoc]
        exact List.prefix_append _ _
      comp := by computable_tac }
  alice := id
  alice_mono := fun _ _ h => h
  alice_comp := Computable.id
  locateB := id
  locateB_mono := fun _ _ h => h
  locateB_comp := Computable.id

theorem survivesB_prefixThenTrueWorld (pref : List Bool) :
    (prefixThenTrueWorld pref).SurvivesB = Set.univ := by
  ext ω
  simp only [OntologicalWorld.SurvivesB, Set.mem_ofPred_eq, MonoMachine.OutputsForever,
    OntologicalWorld.bobMachine, prefixThenTrueWorld, id_eq, List.length_append,
    List.length_map, Tape.length_take, Set.mem_univ, iff_true]
  exact fun m => ⟨m, Nat.le_add_left m pref.length⟩

theorem thirdPersonLaw_prefixThenTrueWorld_cyl_of_prefix {pref x : List Bool} (hx : x <+: pref) :
    (prefixThenTrueWorld pref).thirdPersonLaw (cyl x) = 1 := by
  have hS1 : tapeMeasure (prefixThenTrueWorld pref).SurvivesB = 1 := by
    rw [survivesB_prefixThenTrueWorld, measure_univ]
  rw [OntologicalWorld.thirdPersonLaw_eq_law_of_survives_ae _ hS1,
    law_cyl (isBitMeasure_of_outputsForever fun ω => by
      have : ω ∈ (prefixThenTrueWorld pref).SurvivesB := by
        rw [survivesB_prefixThenTrueWorld]; trivial
      exact this), M]
  have hprod : Produces (prefixThenTrueWorld pref).bobMachine x = Set.univ := by
    ext ω
    simp only [Produces, OntologicalWorld.bobMachine, prefixThenTrueWorld, id_eq, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact ⟨0, hx.trans (List.prefix_append _ _)⟩
  rw [hprod, measure_univ]

/-- **Observation 5.3b: Arbitrarily Strong One-Step Changeling Breakdown (`one_step_zombie_breakdown`)**.
For every universal machine `U` and every `ε > 0`, there exist an ontological world
`O : OntologicalWorld Bool` with `tapeMeasure O.SurvivesB = 1` (so Theorem 5.2's asymptotic merging
holds as `t → ∞`!) and a reachable Bob state `x` (`O.thirdPersonLaw (cyl x) = 1`) at which
`condVariation O.thirdPersonLaw (algPriorMeasure U) x > 1 - ε`. -/
theorem one_step_zombie_breakdown {U : MonoMachine Bool} (hU : Universal U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (O : OntologicalWorld Bool) (x : List Bool),
      tapeMeasure O.SurvivesB = 1 ∧
      O.thirdPersonLaw (cyl x) = 1 ∧
      1 - ε < condVariation O.thirdPersonLaw (algPriorMeasure U) x := by
  have hlim : Tendsto (fun n => (normCond U (List.replicate n true) true).toReal) atTop (𝓝 1) := by
    have hc := hU.tendsto_cond_replicate_true
    have hcr : Tendsto (fun n => (SOA.Solomonoff.cond U (List.replicate n true) [true]).toReal)
        atTop (𝓝 1) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hc
      rwa [ENNReal.toReal_one] at hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hcr tendsto_const_nhds (fun n => ?_) fun n => ?_
    · exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top (normCond_le_one U _ _))
        (cond_singleton_le_normCond U _ _)
    · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (normCond_le_one U _ _)
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self 1 hε))).exists
  set x := List.replicate n true
  set O := prefixThenTrueWorld (x ++ [false])
  refine ⟨O, x, ?_, thirdPersonLaw_prefixThenTrueWorld_cyl_of_prefix (List.prefix_append _ _), ?_⟩
  · rw [survivesB_prefixThenTrueWorld, measure_univ]
  · have hOx : O.thirdPersonLaw (cyl x) = 1 :=
      thirdPersonLaw_prefixThenTrueWorld_cyl_of_prefix (List.prefix_append _ _)
    have hOxf : O.thirdPersonLaw (cyl (x ++ [false])) = 1 :=
      thirdPersonLaw_prefixThenTrueWorld_cyl_of_prefix List.prefix_rfl
    have hOcond : O.thirdPersonLaw[|cyl x].real (cyl (x ++ [false])) = 1 := by
      rw [measureReal_def, cond_apply (measurableSet_cyl x),
        Set.inter_eq_right.2 (cyl_append_subset x [false]), hOx, hOxf, inv_one, one_mul,
        ENNReal.toReal_one]
    have hsum1 : normCond U x false + normCond U x true = 1 := by
      have := sum_normCond U x fun h =>
        (hU.M_pos (x ++ [true])).ne' ((Finset.sum_eq_zero_iff.1 h) true (Finset.mem_univ _))
      rwa [Fintype.sum_bool, add_comm] at this
    have hsumR : (normCond U x false).toReal + (normCond U x true).toReal = 1 := by
      rw [← ENNReal.toReal_add
        (ne_top_of_le_ne_top ENNReal.one_ne_top (normCond_le_one U x false))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (normCond_le_one U x true)), hsum1,
        ENNReal.toReal_one]
    have hUcond : (algPriorMeasure U)[|cyl x].real (cyl (x ++ [false])) =
        1 - (normCond U x true).toReal := by
      rw [measureReal_def, algPriorMeasure_cond_cyl_singleton hU x false]
      linarith
    have htv := abs_cond_sub_le_condVariation (P := O.thirdPersonLaw) (Q := algPriorMeasure U)
      (x := x) (measurableSet_cyl (x ++ [false]))
    rw [hOcond, hUcond, sub_sub_cancel, abs_of_nonneg ENNReal.toReal_nonneg] at htv
    exact hn.trans_le htv

/-- **Observation 5.3c: Prescribed World-Complexity Gap Breakdown (`horizon_zombie_breakdown`)**.
At *any* observer state `x : List Bool` and for *any* complexity gap `L : ℕ`, there exists an
ontological world `O : OntologicalWorld Bool` with `tapeMeasure O.SurvivesB = 1` and
`O.thirdPersonLaw (cyl x) = 1` such that:
1. `1 - (2⁻¹ : ℝ) ^ L ≤ condVariation O.thirdPersonLaw (algPriorMeasure U) x`; and
2. Every program `p` simulating `O.bobMachine` on `U` has length at least `L` (`L ≤ p.length`). -/
theorem horizon_zombie_breakdown {U : MonoMachine Bool} (hU : Universal U)
    (x : List Bool) (L : ℕ) :
    ∃ O : OntologicalWorld Bool,
      tapeMeasure O.SurvivesB = 1 ∧
      O.thirdPersonLaw (cyl x) = 1 ∧
      1 - (2⁻¹ : ℝ) ^ L ≤ condVariation O.thirdPersonLaw (algPriorMeasure U) x ∧
      ∀ p : List Bool, Simulates U O.bobMachine p → L ≤ p.length := by
  set Q := (algPriorMeasure U)[|cyl x]
  have hx0 : algPriorMeasure U (cyl x) ≠ 0 := by
    rw [hU.algPriorMeasure_cyl]
    exact ((hU.M_pos x).trans_le (M_le_algPrior U x)).ne'
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hx0
  have hpart : ∑ y ∈ words Bool L, Q.real (cyl (x ++ y)) = 1 := by
    rw [sum_cond_cyl_append (algPriorMeasure U) x Finset.Subset.rfl]
    have hsupeq : (⋃ y ∈ words Bool L, cyl (x ++ y)) = cyl x := by
      ext ω
      simp only [Set.mem_iUnion, mem_words, cyl, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, rfl, hω⟩
        rw [List.length_append] at hω
        rw [← Tape.take_take ω (Nat.le_add_right x.length y.length), hω, List.take_left]
      · intro hω
        refine ⟨(Tape.shift x.length ω).take L, Tape.length_take _ _, ?_⟩
        rw [List.length_append, Tape.length_take, Tape.take_add, hω]
    rw [hsupeq, cond_cyl_real_apply, Set.inter_self, inv_mul_cancel₀]
    exact (ENNReal.toReal_pos hx0 (measure_ne_top _ _)).ne'
  have hcard : (words Bool L).card = 2 ^ L := by
    have : words Bool L = (bitWords L).toFinset := by
      ext y
      simp [mem_words]
    rw [this, List.toFinset_card_of_nodup (nodup_bitWords L), length_bitWords]
  have hex : ∃ y ∈ words Bool L, Q.real (cyl (x ++ y)) ≤ (2⁻¹ : ℝ) ^ L := by
    by_contra hall
    push Not at hall
    have hsum_const : ∑ _y ∈ words Bool L, (2⁻¹ : ℝ) ^ L =
        ((words Bool L).card : ℝ) * (2⁻¹ : ℝ) ^ L := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hgt : ((words Bool L).card : ℝ) * (2⁻¹ : ℝ) ^ L <
        ∑ y ∈ words Bool L, Q.real (cyl (x ++ y)) := by
      rw [← hsum_const]
      exact Finset.sum_lt_sum_of_nonempty
        (Finset.card_pos.1 (by rw [hcard]; exact Nat.two_pow_pos L)) hall
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
      hpart] at hgt
    exact lt_irrefl 1 hgt
  obtain ⟨y, _, hyle⟩ := hex
  set O := prefixThenTrueWorld (x ++ y)
  have hS1 : tapeMeasure O.SurvivesB = 1 := by
    rw [survivesB_prefixThenTrueWorld, measure_univ]
  have hOx : O.thirdPersonLaw (cyl x) = 1 :=
    thirdPersonLaw_prefixThenTrueWorld_cyl_of_prefix (List.prefix_append _ _)
  have hOxy : O.thirdPersonLaw (cyl (x ++ y)) = 1 :=
    thirdPersonLaw_prefixThenTrueWorld_cyl_of_prefix List.prefix_rfl
  refine ⟨O, hS1, hOx, ?_, ?_⟩
  · have hOcond : O.thirdPersonLaw[|cyl x].real (cyl (x ++ y)) = 1 := by
      rw [measureReal_def, cond_apply (measurableSet_cyl x),
        Set.inter_eq_right.2 (cyl_append_subset x y), hOx, hOxy, inv_one, one_mul,
        ENNReal.toReal_one]
    have htv := abs_cond_sub_le_condVariation (P := O.thirdPersonLaw) (Q := algPriorMeasure U)
      (x := x) (measurableSet_cyl (x ++ y))
    have hsub : 1 - (2⁻¹ : ℝ) ^ L ≤ |O.thirdPersonLaw[|cyl x].real (cyl (x ++ y)) -
        Q.real (cyl (x ++ y))| := by
      rw [hOcond]
      have h01 : Q.real (cyl (x ++ y)) ≤ 1 := measureReal_le_one
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact hsub.trans htv
  · intro p hp
    have hdom := hp.dominates (x ++ y)
    have hM1 : M O.bobMachine (x ++ y) = 1 := by
      have hprod : Produces O.bobMachine (x ++ y) = Set.univ := by
        ext ω
        simp only [Produces, OntologicalWorld.bobMachine, O, prefixThenTrueWorld, id_eq,
          Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨0, List.prefix_append _ _⟩
      rw [M, hprod, measure_univ]
    rw [hM1, mul_one] at hdom
    have halg : (2⁻¹ : ℝ) ^ p.length ≤ (algPrior U (x ++ y)).toReal := by
      have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (algPrior_le_one U _))
        (hdom.trans (M_le_algPrior U (x ++ y)))
      simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using this
    have hQge : (algPrior U (x ++ y)).toReal ≤ Q.real (cyl (x ++ y)) := by
      rw [show Q.real (cyl (x ++ y)) =
        ((algPriorMeasure U).real (cyl x))⁻¹ * (algPriorMeasure U).real (cyl x ∩ cyl (x ++ y)) from
        cond_cyl_real_apply _ _ _, Set.inter_eq_right.2 (cyl_append_subset x y),
        measureReal_def, measureReal_def, hU.algPriorMeasure_cyl, hU.algPriorMeasure_cyl]
      have hxle1 : (algPrior U x).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (algPrior_le_one U x)
      have hxpos : 0 < (algPrior U x).toReal :=
        ENNReal.toReal_pos (by rwa [← hU.algPriorMeasure_cyl])
          (ne_top_of_le_ne_top ENNReal.one_ne_top (algPrior_le_one U x))
      have hinv : 1 ≤ ((algPrior U x).toReal)⁻¹ := one_le_inv₀ hxpos |>.2 hxle1
      calc (algPrior U (x ++ y)).toReal = 1 * (algPrior U (x ++ y)).toReal := (one_mul _).symm
        _ ≤ ((algPrior U x).toReal)⁻¹ * (algPrior U (x ++ y)).toReal :=
          mul_le_mul_of_nonneg_right hinv ENNReal.toReal_nonneg
    have hpow : (2⁻¹ : ℝ) ^ p.length ≤ (2⁻¹ : ℝ) ^ L := (halg.trans hQge).trans hyle
    by_contra hlt
    push Not at hlt
    have hstrict : (2⁻¹ : ℝ) ^ L < (2⁻¹ : ℝ) ^ p.length :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hlt
    exact not_lt_of_ge hpow hstrict

end ProbabilisticZombies

/-! ### Non-vacuity witness & negative test -/

section NonVacuity

/-- **Concrete Multi-Observer World (`meteoriteWorld`)** (Müller Figure 4):
The first tape bit `ω 0` determines whether a meteorite hits Bob (`ω 0 = false`: Bob's memory
stays empty forever; `ω 0 = true`: Bob survives and observes the subsequent fair-coin world bits
`ω 1, ω 2, …`). Meanwhile Alice always survives (`tapeMeasure meteoriteWorld.SurvivesA = 1`) and
observes the full trajectory `ω 1, ω 2, …`. -/
def meteoriteWorld : OntologicalWorld (Bool × Bool) where
  world :=
    { run := fun p => (p.drop 1).map fun b => (p.getD 0 false, b)
      mono := fun p q hpq => by
        obtain ⟨t, rfl⟩ := hpq
        cases p with
        | nil => exact List.nil_prefix
        | cons b₀ rest =>
          simp only [List.cons_append, List.drop_succ_cons, List.drop_zero,
            List.getD_cons_zero, List.map_append]
          exact List.prefix_append _ _
      comp := by computable_tac }
  alice := List.map Prod.snd
  alice_mono := fun _ _ h => h.map Prod.snd
  alice_comp := computable_list_map Computable.snd
  locateB := fun u => bif (u.getD 0 (false, false)).1 then u.map Prod.snd else []
  locateB_mono := fun u v huv => by
    obtain ⟨t, rfl⟩ := huv
    cases u with
    | nil => exact List.nil_prefix
    | cons a rest =>
      cases a with
      | mk b₀ b =>
        cases b₀
        · exact List.nil_prefix
        · simp only [List.cons_append, List.getD_cons_zero, Bool.cond_true, List.map_cons,
            List.map_append]
          exact List.cons_prefix_cons.2 ⟨rfl, List.prefix_append _ _⟩
  locateB_comp := by computable_tac

/-- In `meteoriteWorld`, Alice survives on every world trajectory (`P(SurvivesA) = 1`), whereas
Bob survives on exactly half of all world trajectories (`P(SurvivesB) = 1/2`). -/
theorem meteoriteWorld_survival_probs :
    tapeMeasure meteoriteWorld.SurvivesA = 1 ∧ tapeMeasure meteoriteWorld.SurvivesB = 2⁻¹ := by
  have hA : meteoriteWorld.SurvivesA = Set.univ := by
    ext ω
    simp only [OntologicalWorld.SurvivesA, Set.mem_ofPred_eq, MonoMachine.OutputsForever,
      OntologicalWorld.aliceMachine, meteoriteWorld, Set.mem_univ, iff_true]
    intro m
    refine ⟨m + 1, ?_⟩
    rw [Tape.take, List.ofFn_succ]
    simp
  have hB : meteoriteWorld.SurvivesB = {ω : Tape | ω.take 1 = [true]} := by
    ext ω
    have h0 : (ω.take 1 = [true]) ↔ ω 0 = true := by
      simp [Tape.take]
    simp only [Set.mem_ofPred_eq, h0, OntologicalWorld.SurvivesB, MonoMachine.OutputsForever,
      OntologicalWorld.bobMachine, meteoriteWorld]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h 1
      cases k with
      | zero => simp [Tape.take] at hk
      | succ k' =>
        rw [Tape.take, List.ofFn_succ] at hk
        cases hω0 : ω 0
        · cases k' with
          | zero => simp [hω0] at hk
          | succ k'' => simp [List.ofFn_succ, hω0] at hk
        · rfl
    · intro hω0 m
      refine ⟨m + 2, ?_⟩
      rw [Tape.take, List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, hω0, List.drop_succ_cons, List.drop_zero, List.map_cons,
        List.getD_cons_zero, Bool.cond_true, List.length_cons, List.length_map, List.length_ofFn]
      omega
  rw [hA, measure_univ, hB, tapeMeasure_take_eq (by simp)]
  simp

/-- **Non-vacuity check**: `meteoriteWorld` satisfies all hypotheses of both
`ae_emergent_objective_reality` and `ae_joint_world_sharing` on `universalMachine Bool`, with
non-trivial survival probability `0 < tapeMeasure meteoriteWorld.SurvivesB < 1`. -/
theorem meteoriteWorld_nonvacuous :
    0 < tapeMeasure meteoriteWorld.SurvivesB ∧
    tapeMeasure meteoriteWorld.SurvivesB < 1 ∧
    ∀ᵐ ω ∂tapeMeasure, ω ∈ meteoriteWorld.SurvivesA ∩ meteoriteWorld.SurvivesB →
      Tendsto (fun n => condVariation meteoriteWorld.thirdPersonLaw
        (algPriorMeasure (universalMachine Bool)) ((meteoriteWorld.bobMachine.outSeq ω).take n))
        atTop (𝓝 0) := by
  obtain ⟨hA, hB⟩ := meteoriteWorld_survival_probs
  refine ⟨by rw [hB]; norm_num, by rw [hB]; norm_num, ?_⟩
  have hjoint := meteoriteWorld.ae_joint_world_sharing (universalMachine_universal Bool) (universalMachine_universal Bool)
    (by rw [hA]; exact one_ne_zero) (by rw [hB]; simp)
  filter_upwards [hjoint] with ω hω hmem
  exact (hω hmem).2.2

/-- **Negative test**: the hypothesis `tapeMeasure O.SurvivesB ≠ 0` cannot be dropped for
`isProbabilityMeasure_thirdPersonLaw`: when Bob never survives (`locateB = fun _ => []`),
`O.thirdPersonLaw = 0` is the zero measure, not a probability measure. -/
theorem thirdPersonLaw_eq_zero_of_never_survives :
    ∃ O : OntologicalWorld Bool, tapeMeasure O.SurvivesB = 0 ∧ O.thirdPersonLaw Set.univ = 0 := by
  let O : OntologicalWorld Bool :=
    { world := copyMachine
      alice := id
      alice_mono := fun _ _ h => h
      alice_comp := Computable.id
      locateB := fun _ => []
      locateB_mono := fun _ _ _ => List.prefix_rfl
      locateB_comp := Computable.const [] }
  have hempty : O.SurvivesB = ∅ := by
    ext ω
    simp only [OntologicalWorld.SurvivesB, Set.mem_ofPred_eq, MonoMachine.OutputsForever,
      OntologicalWorld.bobMachine, O, List.length_nil, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨1, fun m => by omega⟩
  refine ⟨O, by rw [hempty, measure_empty], ?_⟩
  change ((tapeMeasure[|O.SurvivesB]).map O.bobMachine.outSeq) Set.univ = 0
  rw [hempty, cond_empty, Measure.map_zero]
  simp

end NonVacuity

/-! ### Interactive Physical Communication & Intersubjective Agreement -/

section IntersubjectiveCommunication

/-- **Asymptotic Agreement Along Shared Public Reports (`ae_shared_reports_no_i_o_disagreement`)**:
Let `P` be a finite measure on public binary report sequences (e.g. a stream of encoded
bounded-precision posterior reports) and let `Q₁, Q₂` be any two finite priors dominating `P`
(`P ≪ Q₁` and `P ≪ Q₂`, such as `algPriorMeasure U₁` and `algPriorMeasure U₂` for two observers'
reference machines). Then along `P`-almost every trajectory `τ`:
1. `Q₁` and `Q₂` merge in conditional total variation (`condVariation Q₁ Q₂ (τ.take n) → 0`), and
2. for every measurable event `E` and every `ε > 0`, the two observers **cannot disagree on `E`
   by `≥ ε` infinitely often** (`¬ ∃ᶠ n in atTop, ε ≤ |Q₁[|cyl (τ.take n)].real E - Q₂[|cyl (τ.take n)].real E|`). -/
theorem ae_shared_reports_no_i_o_disagreement {P Q₁ Q₂ : Measure Tape}
    [IsFiniteMeasure P] [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    (hPQ₁ : P ≪ Q₁) (hPQ₂ : P ≪ Q₂) :
    ∀ᵐ τ ∂P,
      Tendsto (fun n => condVariation Q₁ Q₂ (τ.take n)) atTop (𝓝 0) ∧
      ∀ (E : Set Tape), MeasurableSet E → ∀ {ε : ℝ}, 0 < ε →
        ¬ ∃ᶠ n in atTop, ε ≤ |Q₁[|cyl (τ.take n)].real E - Q₂[|cyl (τ.take n)].real E| := by
  filter_upwards [ae_tendsto_condVariation hPQ₁, ae_tendsto_condVariation hPQ₂] with τ h₁ h₂
  have hsum : Tendsto (fun n => condVariation P Q₁ (τ.take n) + condVariation P Q₂ (τ.take n))
      atTop (𝓝 0) := by
    simpa using h₁.add h₂
  have htv : Tendsto (fun n => condVariation Q₁ Q₂ (τ.take n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => condVariation_nonneg Q₁ Q₂ _)
      (fun n => condVariation_triangle P Q₁ Q₂ (τ.take n)) hsum
  refine ⟨htv, fun E hE {ε} hε hfreq => ?_⟩
  have hev : ∀ᶠ n in atTop, |Q₁[|cyl (τ.take n)].real E - Q₂[|cyl (τ.take n)].real E| < ε := by
    filter_upwards [htv.eventually (gt_mem_nhds hε)] with n hn
    exact (abs_cond_sub_le_condVariation hE).trans_lt hn
  exact (hfreq.and_eventually hev).exists.elim fun _ ⟨hge, hlt⟩ => not_lt_of_ge hge hlt

namespace OntologicalWorld

/-- A **shared public communication/report channel** inside an `OntologicalWorld Ω`:
`publicStream` extracts the growing public transcript (such as Bob's public experience and
posterior reports) from the world history, while `fromAlice` and `fromBob` computably and
monotonically extract that same public transcript from Alice's and Bob's local observer states on
trajectories where both survive and communicate (`SurvivesPublic`). -/
structure PublicChannel {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω) where
  /-- Public communication transcript extracted from finite world histories. -/
  publicStream : List Ω → List Bool
  public_mono : ∀ u v : List Ω, u <+: v → publicStream u <+: publicStream v
  public_comp : Computable publicStream
  /-- Alice's local readout of the shared public transcript from her observer state. -/
  fromAlice : List Bool → List Bool
  fromAlice_mono : ∀ x y : List Bool, x <+: y → fromAlice x <+: fromAlice y
  fromAlice_comp : Computable fromAlice
  /-- Bob's local readout of the shared public transcript from his observer state. -/
  fromBob : List Bool → List Bool
  fromBob_mono : ∀ x y : List Bool, x <+: y → fromBob x <+: fromBob y
  fromBob_comp : Computable fromBob
  /-- Consistency on joint communication trajectories: Alice's and Bob's local public-transcript
  readouts agree with `publicStream` on all finite world prefixes along `SurvivesA ∩ SurvivesB`. -/
  alice_reads_public : ∀ ω ∈ O.SurvivesA ∩ O.SurvivesB, ∀ t,
    fromAlice (O.alice (O.world.run (ω.take t))) = publicStream (O.world.run (ω.take t))
  bob_reads_public : ∀ ω ∈ O.SurvivesA ∩ O.SurvivesB, ∀ t,
    fromBob (O.locateB (O.world.run (ω.take t))) = publicStream (O.world.run (ω.take t))

namespace PublicChannel

variable {Ω : Type} [Primcodable Ω] {O : OntologicalWorld Ω} (C : O.PublicChannel)

/-- Third-person monotone machine generating the public communication stream. -/
def publicMachine : MonoMachine Bool where
  run p := C.publicStream (O.world.run p)
  mono p q hpq := C.public_mono _ _ (O.world.mono p q hpq)
  comp := C.public_comp.comp O.world.comp

@[simp]
theorem publicMachine_run (p : List Bool) :
    C.publicMachine.run p = C.publicStream (O.world.run p) := rfl

/-- Alice's composite monotone machine for the public transcript. -/
def alicePublicMachine : MonoMachine Bool where
  run p := C.fromAlice (O.aliceMachine.run p)
  mono p q hpq := C.fromAlice_mono _ _ (O.aliceMachine.mono p q hpq)
  comp := C.fromAlice_comp.comp O.aliceMachine.comp

@[simp]
theorem alicePublicMachine_run (p : List Bool) :
    C.alicePublicMachine.run p = C.fromAlice (O.aliceMachine.run p) := rfl

/-- Bob's composite monotone machine for the public transcript. -/
def bobPublicMachine : MonoMachine Bool where
  run p := C.fromBob (O.bobMachine.run p)
  mono p q hpq := C.fromBob_mono _ _ (O.bobMachine.mono p q hpq)
  comp := C.fromBob_comp.comp O.bobMachine.comp

@[simp]
theorem bobPublicMachine_run (p : List Bool) :
    C.bobPublicMachine.run p = C.fromBob (O.bobMachine.run p) := rfl

/-- Event of world trajectories on which Alice, Bob, and their shared public communication channel
all grow without bound. -/
def SurvivesPublic : Set Tape :=
  (O.SurvivesA ∩ O.SurvivesB) ∩ {ω | C.publicMachine.OutputsForever ω}

@[simp]
theorem mem_survivesPublic {ω : Tape} :
    ω ∈ C.SurvivesPublic ↔
      (ω ∈ O.SurvivesA ∧ ω ∈ O.SurvivesB) ∧ C.publicMachine.OutputsForever ω := Iff.rfl

theorem measurableSet_survivesPublic : MeasurableSet C.SurvivesPublic :=
  ((measurableSet_survivesA O).inter (measurableSet_survivesB O)).inter
    (measurableSet_outputsForever C.publicMachine)

def readout : SurvivingReadout :=
  ⟨C.publicMachine, C.SurvivesPublic, C.measurableSet_survivesPublic, fun _ h => h.2⟩

/-- The law of the public stream conditioned on joint survival. -/
noncomputable def publicLaw : Measure Tape := C.readout.law

theorem isProbabilityMeasure_publicLaw (hSurv : tapeMeasure C.SurvivesPublic ≠ 0) :
    IsProbabilityMeasure C.publicLaw := C.readout.isProbabilityMeasure_law hSurv

theorem outSeq_alice_eq_public {ω : Tape} (hω : ω ∈ C.SurvivesPublic) :
    C.alicePublicMachine.outSeq ω = C.publicMachine.outSeq ω :=
  outSeq_eq_of_forall_run_take fun n => C.alice_reads_public ω hω.1 n

theorem outSeq_bob_eq_public {ω : Tape} (hω : ω ∈ C.SurvivesPublic) :
    C.bobPublicMachine.outSeq ω = C.publicMachine.outSeq ω :=
  outSeq_eq_of_forall_run_take fun n => C.bob_reads_public ω hω.1 n

theorem publicLaw_absolutelyContinuous {U : MonoMachine Bool} (hU : Universal U)
    (hSurv : tapeMeasure C.SurvivesPublic ≠ 0) : C.publicLaw ≪ algPriorMeasure U :=
  C.readout.law_absolutelyContinuous hU hSurv

/-- **Intersubjective Public Prediction & Universal-Prior Agreement
(`ae_intersubjective_public_prediction`)**:
For any two universal monotone machines `U_A, U_B` (representing Alice's and Bob's first-person
inductive priors), whenever `tapeMeasure C.SurvivesPublic ≠ 0`, on `tapeMeasure`-almost every world
trajectory `ω ∈ C.SurvivesPublic`:
1. Alice's universal prior `algPrior U_A` along her observed public transcript
   `C.alicePublicMachine.outSeq ω` merges uniformly over all finite horizons (`MergesAlong`) and in
   total variation (`condVariation`) with the third-person law `C.publicLaw` of Bob's public
   reports;
2. Bob's universal prior `algPrior U_B` along `C.bobPublicMachine.outSeq ω` likewise merges with
   `C.publicLaw`; and
3. Alice's and Bob's universal priors merge **with each other** in total variation along the shared
   public transcript, so they cannot disagree by `≥ ε` infinitely often on any measurable event `E`. -/
theorem ae_intersubjective_public_prediction {U_A U_B : MonoMachine Bool}
    (hUA : Universal U_A) (hUB : Universal U_B) (hSurv : tapeMeasure C.SurvivesPublic ≠ 0) :
    ∀ᵐ ω ∂tapeMeasure, ω ∈ C.SurvivesPublic →
      MergesAlong (fun x => (algPrior U_A x).toReal) (prefixMass C.publicLaw)
        (C.alicePublicMachine.outSeq ω) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_A)
        ((C.alicePublicMachine.outSeq ω).take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_B)
        ((C.bobPublicMachine.outSeq ω).take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation (algPriorMeasure U_A) (algPriorMeasure U_B)
        ((C.alicePublicMachine.outSeq ω).take n)) atTop (𝓝 0) := by
  have := C.isProbabilityMeasure_publicLaw hSurv
  have hag := ae_shared_reports_no_i_o_disagreement
    (C.publicLaw_absolutelyContinuous hUA hSurv) (C.publicLaw_absolutelyContinuous hUB hSurv)
  filter_upwards [C.readout.ae_merging_on_event hUA hSurv,
    C.readout.ae_merging_on_event hUB hSurv, C.readout.ae_on_event hag] with ω hA hB hAB hω
  rw [C.outSeq_alice_eq_public hω, C.outSeq_bob_eq_public hω]
  exact ⟨(hA hω).1, (hA hω).2, (hB hω).2, (hAB hω).1⟩

end PublicChannel

end OntologicalWorld

/-- Concrete non-vacuous `PublicChannel` on `meteoriteWorld`: when Bob survives the initial
meteorite (`ω 0 = true`, probability `1/2`), Alice and Bob share the ongoing public bit stream
`ω 1, ω 2, …`. -/
def meteoritePublicChannel : meteoriteWorld.PublicChannel where
  publicStream := meteoriteWorld.locateB
  public_mono := meteoriteWorld.locateB_mono
  public_comp := meteoriteWorld.locateB_comp
  fromAlice := id
  fromAlice_mono := fun _ _ h => h
  fromAlice_comp := Computable.id
  fromBob := id
  fromBob_mono := fun _ _ h => h
  fromBob_comp := Computable.id
  alice_reads_public := fun ω hω t => by
    have hB : ω 0 = true := by
      obtain ⟨k, hk⟩ := hω.2 1
      cases k with
      | zero => simp [meteoriteWorld, Tape.take] at hk
      | succ k' =>
        rw [Tape.take, List.ofFn_succ] at hk
        cases h0 : ω 0
        · cases k' with
          | zero => simp [meteoriteWorld, h0] at hk
          | succ k'' =>
            simp [meteoriteWorld, List.ofFn_succ, h0] at hk
        · rfl
    cases t with
    | zero => simp [meteoriteWorld, Tape.take]
    | succ t' =>
      cases t' with
      | zero => simp [meteoriteWorld, Tape.take]
      | succ t'' =>
        rw [Tape.take, List.ofFn_succ, List.ofFn_succ]
        simp [meteoriteWorld, hB]
  bob_reads_public := fun _ _ _ => rfl

theorem meteoritePublicChannel_nonvacuous :
    tapeMeasure meteoritePublicChannel.SurvivesPublic = 2⁻¹ := by
  obtain ⟨_, hB⟩ := meteoriteWorld_survival_probs
  have heq : meteoritePublicChannel.SurvivesPublic = meteoriteWorld.SurvivesB := by
    ext ω
    refine ⟨fun h => h.1.2, fun hωB => ⟨⟨fun m => ⟨m + 1, ?_⟩, hωB⟩, hωB⟩⟩
    rw [Tape.take, List.ofFn_succ]
    simp [meteoriteWorld]
  rw [heq, hB]

/-! ### Dynamic Private-Information Bayesian Agreement via Bounded-Precision Reports -/

/-- Any squared difference `(f - g)²` of `AEStronglyMeasurable` functions bounded almost everywhere
by `B₁` and `B₂` is integrable on a finite measure space. -/
theorem integrable_sq_sub_of_ae_bdd {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} {B₁ B₂ : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_bdd : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ B₁) (hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ B₂) :
    Integrable (fun ω => (f ω - g ω) ^ 2) μ := by
  refine Integrable.of_bound ((hf.sub hg).pow 2) ((B₁ + B₂) ^ 2) ?_
  filter_upwards [hf_bdd, hg_bdd] with ω h₁ h₂
  have hd : |f ω - g ω| ≤ B₁ + B₂ := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [Real.norm_eq_abs, abs_pow]
  nlinarith [abs_nonneg (f ω - g ω)]

/-- **Pythagorean Identity for Conditional Expectation (`pythagoras_condExp_bounded`)**:
For any sub-σ-algebra `m ≤ mX`, bounded random variable `Y` (`|Y| ≤ B` a.e.), and `m`-strongly
measurable bounded `Z` (`|Z| ≤ D` a.e.), `Y - μ[Y | m]` is orthogonal in `L²(μ)` to `μ[Y | m] - Z`:
`∫ (Y - Z)² dμ = ∫ (Y - μ[Y | m])² dμ + ∫ (μ[Y | m] - Z)² dμ`. -/
theorem pythagoras_condExp_bounded {X : Type*} {m mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hm : m ≤ mX)
    {Y Z : X → ℝ} {B D : ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B)
    (hZ_meas : StronglyMeasurable[m] Z) (hZ_bdd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ D) :
    ∫ ω, (Y ω - Z ω) ^ 2 ∂μ =
      ∫ ω, (Y ω - μ[Y | m] ω) ^ 2 ∂μ + ∫ ω, (μ[Y | m] ω - Z ω) ^ 2 ∂μ := by
  set p := μ[Y | m]
  have hp_meas : StronglyMeasurable[m] p := stronglyMeasurable_condExp
  have hp_ae : AEStronglyMeasurable p μ := (hp_meas.mono hm).aestronglyMeasurable
  have hZ_ae : AEStronglyMeasurable Z μ := (hZ_meas.mono hm).aestronglyMeasurable
  have hp_bdd : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ B := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
  have hY_int : Integrable Y μ := Integrable.of_bound hY_meas B hY_bdd
  have hp_int : Integrable p μ := integrable_condExp
  have hdiff_meas : StronglyMeasurable[m] (p - Z) := hp_meas.sub hZ_meas
  have hdiff_bdd : ∀ᵐ ω ∂μ, ‖(p - Z) ω‖ ≤ B + D := by
    filter_upwards [hp_bdd, hZ_bdd] with ω h1 h2
    exact (norm_sub_le (p ω) (Z ω)).trans (by linarith)
  have h1_int := integrable_sq_sub_of_ae_bdd hY_meas hp_ae hY_bdd hp_bdd
  have h2_int := integrable_sq_sub_of_ae_bdd hp_ae hZ_ae hp_bdd hZ_bdd
  have hcross_int : Integrable (fun ω => 2 * ((p ω - Z ω) * (Y ω - p ω))) μ := by
    exact ((hY_int.sub hp_int).bdd_mul (hp_ae.sub hZ_ae) hdiff_bdd).const_mul 2
  have horth : ∫ ω, (p ω - Z ω) * (Y ω - p ω) ∂μ = 0 := by
    have hpull := condExp_stronglyMeasurable_mul_of_bound hm hdiff_meas (hY_int.sub hp_int) (B + D) hdiff_bdd
    have hsub : μ[Y - p | m] =ᵐ[μ] p - μ[p | m] := condExp_sub hY_int hp_int m
    have hidem : μ[p | m] = p := condExp_of_stronglyMeasurable hm hp_meas hp_int
    have hzero : μ[(p - Z) * (Y - p) | m] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hsub] with ω hp1 hp2
      simp only [Pi.mul_apply, Pi.sub_apply, hidem, sub_self, Pi.zero_apply] at hp1 hp2 ⊢
      rw [hp1, hp2, mul_zero]
    have hint_ce := integral_condExp hm (f := (p - Z) * (Y - p)) (μ := μ)
    rw [integral_congr_ae hzero] at hint_ce
    simp only [Pi.zero_apply, integral_zero] at hint_ce
    exact hint_ce.symm
  calc ∫ ω, (Y ω - Z ω) ^ 2 ∂μ
      = ∫ ω, (((Y ω - p ω) ^ 2 + (p ω - Z ω) ^ 2) + 2 * ((p ω - Z ω) * (Y ω - p ω))) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω => by ring)
    _ = ∫ ω, ((Y ω - p ω) ^ 2 + (p ω - Z ω) ^ 2) ∂μ +
          ∫ ω, 2 * ((p ω - Z ω) * (Y ω - p ω)) ∂μ :=
        integral_add (h1_int.add h2_int) hcross_int
    _ = (∫ ω, (Y ω - p ω) ^ 2 ∂μ + ∫ ω, (p ω - Z ω) ^ 2 ∂μ) +
          2 * ∫ ω, (p ω - Z ω) * (Y ω - p ω) ∂μ := by
        rw [integral_add h1_int h2_int, integral_const_mul]
    _ = ∫ ω, (Y ω - p ω) ^ 2 ∂μ + ∫ ω, (p ω - Z ω) ^ 2 ∂μ := by
        rw [horth, mul_zero, add_zero]

section BoundedPrecisionBayesianAgreement

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- **L² Upward Martingale Convergence for Bounded Random Variables (`tendsto_l2_condExp_filtration`)**:
for any filtration `ℱ : Filtration ℕ mX` and bounded `Y` (`‖Y‖ ≤ B` a.e.), the mean-square residual
`∫ (μ[Y | ⨆ k, ℱ k] - μ[Y | ℱ n])² dμ` converges to `0` as `n → ∞`. -/
theorem tendsto_l2_condExp_filtration (ℱ : Filtration ℕ mX) {Y : X → ℝ} {B : ℝ}
    (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) :
    Tendsto (fun n => ∫ ω, (μ[Y | ⨆ k, ℱ k] ω - μ[Y | ℱ n] ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hm : (⨆ k, ℱ k) ≤ mX := iSup_le fun k => ℱ.le k
  have hp_bdd : ∀ᵐ ω ∂μ, ‖μ[Y | ⨆ k, ℱ k] ω‖ ≤ B := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
  have hconv : ∀ᵐ ω ∂μ,
      Tendsto (fun n => (μ[Y | ⨆ k, ℱ k] ω - μ[Y | ℱ n] ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [tendsto_ae_condExp (ℱ := ℱ) Y] with ω hω
    simpa using ((tendsto_const_nhds (x := μ[Y | ⨆ k, ℱ k] ω)).sub hω).pow 2
  have hmeas_n : ∀ n, AEStronglyMeasurable
      (fun ω => (μ[Y | ⨆ k, ℱ k] ω - μ[Y | ℱ n] ω) ^ 2) μ :=
    fun n => (((stronglyMeasurable_condExp.mono hm).sub
      (stronglyMeasurable_condExp.mono (ℱ.le n))).pow 2).aestronglyMeasurable
  have hbound_n : ∀ n, ∀ᵐ ω ∂μ, ‖(μ[Y | ⨆ k, ℱ k] ω - μ[Y | ℱ n] ω) ^ 2‖ ≤ (B + B) ^ 2 := fun n => by
    filter_upwards [hp_bdd, ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ n) hY_bdd] with ω h1 h2
    have hd : |μ[Y | ⨆ k, ℱ k] ω - μ[Y | ℱ n] ω| ≤ B + B := by
      rw [← Real.norm_eq_abs]; exact (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  simpa using tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2) hmeas_n
    (integrable_const _) hbound_n hconv

private theorem integral_sq_sub_le_of_ae_abs_le {f g : X → ℝ} {δ : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (herr : ∀ᵐ ω ∂μ, |g ω - f ω| ≤ δ) :
    ∫ ω, (f ω - g ω) ^ 2 ∂μ ≤ δ ^ 2 := by
  have hsq : ∀ᵐ ω ∂μ, ‖(f ω - g ω) ^ 2‖ ≤ δ ^ 2 := by
    filter_upwards [herr] with ω h
    rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact le_trans (integral_mono_ae (Integrable.of_bound ((hf.sub hg).pow 2) _ hsq)
    (integrable_const (δ ^ 2)) (hsq.mono fun _ h => (le_abs_self _).trans h)) (by simp)

omit [IsProbabilityMeasure μ] in
private theorem ae_norm_le_of_error {p q : X → ℝ} {B δ : ℝ}
    (hp : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ B) (herr : ∀ᵐ ω ∂μ, |q ω - p ω| ≤ δ) :
    ∀ᵐ ω ∂μ, ‖q ω‖ ≤ δ + B := by
  filter_upwards [herr, hp] with ω he h
  simpa using (norm_add_le (q ω - p ω) (p ω)).trans (add_le_add he h)

private theorem integral_sq_sub_le_three_mul {a b p q : X → ℝ} {B D : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    (ha_bdd : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ B) (hb_bdd : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ B)
    (hp_bdd : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ B) (hq_bdd : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ D) :
    ∫ ω, (a ω - b ω) ^ 2 ∂μ ≤
      3 * (∫ ω, (b ω - q ω) ^ 2 ∂μ + ∫ ω, (p ω - q ω) ^ 2 ∂μ + ∫ ω, (a ω - p ω) ^ 2 ∂μ) := by
  have hint_ab := integrable_sq_sub_of_ae_bdd ha hb ha_bdd hb_bdd
  have hint_t1 := integrable_sq_sub_of_ae_bdd hb hq hb_bdd hq_bdd
  have hint_t2 := integrable_sq_sub_of_ae_bdd hp hq hp_bdd hq_bdd
  have hint_t3 := integrable_sq_sub_of_ae_bdd ha hp ha_bdd hp_bdd
  calc ∫ ω, (a ω - b ω) ^ 2 ∂μ
      ≤ ∫ ω, 3 * (((b ω - q ω) ^ 2 + (p ω - q ω) ^ 2) + (a ω - p ω) ^ 2) ∂μ := by
        refine integral_mono hint_ab (((hint_t1.add hint_t2).add hint_t3).const_mul 3) fun ω => ?_
        nlinarith [sq_nonneg ((a ω - p ω) - (p ω - q ω)),
          sq_nonneg ((p ω - q ω) - (q ω - b ω)),
          sq_nonneg ((q ω - b ω) - (a ω - p ω))]
    _ = 3 * ∫ ω, (((b ω - q ω) ^ 2 + (p ω - q ω) ^ 2) + (a ω - p ω) ^ 2) ∂μ :=
        integral_const_mul _ _
    _ = 3 * (∫ ω, ((b ω - q ω) ^ 2 + (p ω - q ω) ^ 2) ∂μ + ∫ ω, (a ω - p ω) ^ 2 ∂μ) :=
        congrArg (3 * ·) (integral_add (hint_t1.add hint_t2) hint_t3)
    _ = 3 * (∫ ω, (b ω - q ω) ^ 2 ∂μ + ∫ ω, (p ω - q ω) ^ 2 ∂μ + ∫ ω, (a ω - p ω) ^ 2 ∂μ) :=
        congrArg (fun x => 3 * (x + _)) (integral_add hint_t1 hint_t2)

/-- **Quantitative Bounded-Precision Bayesian Agreement (`l2_disagreement_le_of_bounded_precision_reports`)**:
Let `ℱ_A, ℱ_B : Filtration ℕ mX` be two Bayesian observers' growing information filtrations on a
probability space `(X, mX, μ)`, and let `Y` be a bounded real random variable.
Suppose at each round `n`, Alice broadcasts a bounded-precision posterior report `q_A n` (`ℱ_A n`-measurable,
heard by Bob at `ℱ_B (n + 1)`) and Bob broadcasts `q_B n` (`ℱ_B n`-measurable, heard by Alice at
`ℱ_A (n + 1)`), with quantization error `|q_A n - μ[Y | ℱ_A n]| ≤ δ` and `|q_B n - μ[Y | ℱ_B n]| ≤ δ`.
Then their asymptotic posteriors `p_A_∞ = μ[Y | ⨆ n, ℱ_A n]` and
`p_B_∞ = μ[Y | ⨆ n, ℱ_B n]` satisfy:
`∫ ω, (p_A_∞ ω - p_B_∞ ω) ^ 2 ∂μ ≤ 9 * δ ^ 2`. -/
theorem l2_disagreement_le_of_bounded_precision_reports
    (ℱ_A ℱ_B : Filtration ℕ mX) {Y : X → ℝ} {B : ℝ}
    (hY_meas : AEStronglyMeasurable Y μ) (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B)
    (q_A q_B : ℕ → X → ℝ) {δ : ℝ}
    (hqA_self : ∀ n, StronglyMeasurable[ℱ_A n] (q_A n))
    (hqA_hear : ∀ n, StronglyMeasurable[ℱ_B (n + 1)] (q_A n))
    (hqB_self : ∀ n, StronglyMeasurable[ℱ_B n] (q_B n))
    (hqB_hear : ∀ n, StronglyMeasurable[ℱ_A (n + 1)] (q_B n))
    (hqA_err : ∀ n, ∀ᵐ ω ∂μ, |q_A n ω - μ[Y | ℱ_A n] ω| ≤ δ)
    (hqB_err : ∀ n, ∀ᵐ ω ∂μ, |q_B n ω - μ[Y | ℱ_B n] ω| ≤ δ) :
    ∫ ω, (μ[Y | ⨆ n, ℱ_A n] ω -
        μ[Y | ⨆ n, ℱ_B n] ω) ^ 2 ∂μ ≤
      9 * δ ^ 2 := by
  have hmA : (⨆ n, ℱ_A n) ≤ mX := iSup_le fun n => ℱ_A.le n
  have hmB : (⨆ n, ℱ_B n) ≤ mX := iSup_le fun n => ℱ_B.le n
  set pA_inf := μ[Y | ⨆ n, ℱ_A n]
  set pB_inf := μ[Y | ⨆ n, ℱ_B n]
  let e : ℕ → ℝ := fun n =>
    ∫ ω, (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2 ∂μ + ∫ ω, (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2 ∂μ
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    simpa [e, pA_inf, pB_inf] using
      (tendsto_l2_condExp_filtration ℱ_A hY_bdd).add (tendsto_l2_condExp_filtration ℱ_B hY_bdd)
  have hstep : ∀ n : ℕ, ∫ ω, (pA_inf ω - pB_inf ω) ^ 2 ∂μ ≤ 6 * e n + 9 * δ ^ 2 := fun n => by
    have hpAn_bdd1 : ∀ᵐ ω ∂μ, ‖μ[Y | ℱ_A n] ω‖ ≤ B := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
    have hpBn_bdd1 : ∀ᵐ ω ∂μ, ‖μ[Y | ℱ_B n] ω‖ ≤ B := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
    have hqA_bdd := ae_norm_le_of_error hpAn_bdd1 (hqA_err n)
    have hqB_bdd := ae_norm_le_of_error hpBn_bdd1 (hqB_err n)
    have hPyth1 := pythagoras_condExp_bounded hmB hY_meas hY_bdd
      ((hqA_hear n).mono (le_iSup ℱ_B (n + 1))) hqA_bdd
    have hPyth2 := pythagoras_condExp_bounded (ℱ_A.le n) hY_meas hY_bdd (hqA_self n) hqA_bdd
    have hPyth3 := pythagoras_condExp_bounded hmA hY_meas hY_bdd
      (stronglyMeasurable_condExp.mono (le_iSup ℱ_A n)) hpAn_bdd1
    have hPyth4 := pythagoras_condExp_bounded hmA hY_meas hY_bdd
      ((hqB_hear n).mono (le_iSup ℱ_A (n + 1))) hqB_bdd
    have hPyth5 := pythagoras_condExp_bounded (ℱ_B.le n) hY_meas hY_bdd (hqB_self n) hqB_bdd
    have hPyth6 := pythagoras_condExp_bounded hmB hY_meas hY_bdd
      (stronglyMeasurable_condExp.mono (le_iSup ℱ_B n)) hpBn_bdd1
    have herrA_sq := integral_sq_sub_le_of_ae_abs_le
      (stronglyMeasurable_condExp.mono (ℱ_A.le n)).aestronglyMeasurable
      ((hqA_self n).mono (ℱ_A.le n)).aestronglyMeasurable (hqA_err n)
    have herrB_sq := integral_sq_sub_le_of_ae_abs_le
      (stronglyMeasurable_condExp.mono (ℱ_B.le n)).aestronglyMeasurable
      ((hqB_self n).mono (ℱ_B.le n)).aestronglyMeasurable (hqB_err n)
    have hnonneg_B : 0 ≤ ∫ ω, (pA_inf ω - q_B n ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hnonneg_eB : 0 ≤ ∫ ω, (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have htri := integral_sq_sub_le_three_mul
      (stronglyMeasurable_condExp.mono hmA).aestronglyMeasurable
      (stronglyMeasurable_condExp.mono hmB).aestronglyMeasurable
      (stronglyMeasurable_condExp.mono (ℱ_A.le n)).aestronglyMeasurable
      ((hqA_self n).mono (ℱ_A.le n)).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd) (ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd)
      hpAn_bdd1 hqA_bdd
    dsimp only [e] at *
    linarith
  have hlim_rhs : Tendsto (fun n => 6 * e n + 9 * δ ^ 2) atTop (𝓝 (9 * δ ^ 2)) := by
    simpa using (he_tendsto.const_mul 6).add_const (9 * δ ^ 2)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hstep)

/-- **Asymptotic Agreement Under Refining Bounded-Precision Posterior Reports
(`ae_no_i_o_disagreement_of_refining_reports`)**:
If at round `n` Alice and Bob exchange finite-bit posterior reports of precision `δ n → 0`
(for example, `(n + 1)`-bit dyadic truncations `⌊2^{n+1} p⌋ / 2^{n+1}` with `δ n = 2^{-(n+1)}`),
then for `μ`-almost every `ω`, `|μ[Y | ℱ_A n] ω - μ[Y | ℱ_B n] ω| → 0`,
and for every `ε > 0`, they **cannot disagree by `≥ ε` infinitely often**. -/
theorem ae_no_i_o_disagreement_of_refining_reports
    (ℱ_A ℱ_B : Filtration ℕ mX) {Y : X → ℝ} {B : ℝ}
    (hY_meas : AEStronglyMeasurable Y μ) (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B)
    (q_A q_B : ℕ → X → ℝ) (δ : ℕ → ℝ) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hqA_self : ∀ n, StronglyMeasurable[ℱ_A n] (q_A n))
    (hqA_hear : ∀ n, StronglyMeasurable[ℱ_B (n + 1)] (q_A n))
    (hqB_self : ∀ n, StronglyMeasurable[ℱ_B n] (q_B n))
    (hqB_hear : ∀ n, StronglyMeasurable[ℱ_A (n + 1)] (q_B n))
    (hqA_err : ∀ n, ∀ᵐ ω ∂μ, |q_A n ω - μ[Y | ℱ_A n] ω| ≤ δ n)
    (hqB_err : ∀ n, ∀ᵐ ω ∂μ, |q_B n ω - μ[Y | ℱ_B n] ω| ≤ δ n) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n =>
        |μ[Y | ℱ_A n] ω - μ[Y | ℱ_B n] ω|)
        atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ¬ ∃ᶠ n in atTop,
          ε ≤ |μ[Y | ℱ_A n] ω - μ[Y | ℱ_B n] ω| := by
  have hmA : (⨆ n, ℱ_A n) ≤ mX := iSup_le fun n => ℱ_A.le n
  have hmB : (⨆ n, ℱ_B n) ≤ mX := iSup_le fun n => ℱ_B.le n
  set pA_inf := μ[Y | ⨆ n, ℱ_A n]
  set pB_inf := μ[Y | ⨆ n, ℱ_B n]
  have hint_sq := integrable_sq_sub_of_ae_bdd
    ((stronglyMeasurable_condExp (m := ⨆ n, ℱ_A n)).mono hmA).aestronglyMeasurable
    ((stronglyMeasurable_condExp (m := ⨆ n, ℱ_B n)).mono hmB).aestronglyMeasurable
    (ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd) (ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd)
  have hL2_zero : ∫ ω, (pA_inf ω - pB_inf ω) ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    refine le_of_forall_pos_lt_add fun η hη => ?_
    rw [zero_add]
    set r := Real.sqrt (η / 10)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := (hδ_lim.eventually (gt_mem_nhds hr_pos)).exists_forall_of_atTop
    let shiftA : Filtration ℕ mX :=
      { seq := fun k => ℱ_A (N + k)
        mono' := fun i j hij => ℱ_A.mono (Nat.add_le_add_left hij N)
        le' := fun k => ℱ_A.le (N + k) }
    let shiftB : Filtration ℕ mX :=
      { seq := fun k => ℱ_B (N + k)
        mono' := fun i j hij => ℱ_B.mono (Nat.add_le_add_left hij N)
        le' := fun k => ℱ_B.le (N + k) }
    have hiSupA' : (⨆ k, shiftA k) = ⨆ n, ℱ_A n :=
      le_antisymm (iSup_le fun k => le_iSup ℱ_A (N + k))
        (iSup_le fun n => (ℱ_A.mono (Nat.le_add_left n N)).trans (le_iSup shiftA n))
    have hiSupB' : (⨆ k, shiftB k) = ⨆ n, ℱ_B n :=
      le_antisymm (iSup_le fun k => le_iSup ℱ_B (N + k))
        (iSup_le fun n => (ℱ_B.mono (Nat.le_add_left n N)).trans (le_iSup shiftB n))
    have hle := l2_disagreement_le_of_bounded_precision_reports (μ := μ) shiftA shiftB hY_meas hY_bdd
      (fun k => q_A (N + k)) (fun k => q_B (N + k)) (δ := r)
      (fun k => hqA_self (N + k))
      (fun k => by simpa [shiftB, Nat.add_assoc] using hqA_hear (N + k))
      (fun k => hqB_self (N + k))
      (fun k => by simpa [shiftA, Nat.add_assoc] using hqB_hear (N + k))
      (fun k => (hqA_err (N + k)).mono fun ω h => h.trans (hN (N + k) (Nat.le_add_right N k)).le)
      (fun k => (hqB_err (N + k)).mono fun ω h => h.trans (hN (N + k) (Nat.le_add_right N k)).le)
    rw [hiSupA', hiSupB'] at hle
    have hr_sq : r ^ 2 = η / 10 := Real.sq_sqrt (by positivity)
    linarith
  have hae_eq : (fun ω => (pA_inf ω - pB_inf ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).1 hL2_zero
  filter_upwards [tendsto_ae_condExp (ℱ := ℱ_A) Y, tendsto_ae_condExp (ℱ := ℱ_B) Y, hae_eq]
    with ω hA hB hsq
  have heq_inf : pA_inf ω = pB_inf ω := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  have hlim : Tendsto (fun n => |μ[Y | ℱ_A n] ω - μ[Y | ℱ_B n] ω|) atTop (𝓝 0) := by
    have := (hA.sub hB).abs
    simpa [pA_inf, pB_inf, heq_inf] using this
  refine ⟨hlim, fun {ε} hε hfreq => ?_⟩
  have hev := hlim.eventually (gt_mem_nhds hε)
  exact (hfreq.and_eventually hev).exists.elim fun _ ⟨hge, hlt⟩ => not_lt_of_ge hge hlt

end BoundedPrecisionBayesianAgreement

namespace OntologicalWorld

/-- Round `n` reveals the integer part of the posterior in units of `2^(-(n+1))`. -/
noncomputable def dyadicReport (n : ℕ) (p : ℝ) : ℝ :=
  ⌊(2 : ℝ) ^ (n + 1) * p⌋ / (2 : ℝ) ^ (n + 1)

private theorem measurable_dyadicReport (n : ℕ) : Measurable (dyadicReport n) := by
  unfold dyadicReport
  fun_prop

theorem dyadicReport_error (n : ℕ) (p : ℝ) :
    |dyadicReport n p - p| ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
  let d := (2 : ℝ) ^ (n + 1)
  have hd : 0 < d := by positivity
  change |(⌊d * p⌋ : ℝ) / d - p| ≤ _
  rw [inv_pow, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ hd).2 (by
    simpa [mul_comm] using Int.floor_le (d * p)))), ← one_div,
    sub_div' hd.ne', div_le_div_iff_of_pos_right hd]
  linarith [Int.lt_floor_add_one (d * p), mul_comm d p]

private abbrev Information := Set.Iic (inferInstance : MeasurableSpace Tape)

/-- The σ-algebra generated by the finite private readout after `n` input bits. -/
def signalInformation (T : MonoMachine Bool) (n : ℕ) : Set.Iic (inferInstance : MeasurableSpace Tape) :=
  ⟨MeasurableSpace.comap (fun ω : Tape => T.run (ω.take n)) ⊤,
    fun _ ⟨s, _, hs⟩ => hs ▸ measurableSet_take_mem n (T.run ⁻¹' s)⟩

private noncomputable def report (Y : Tape → ℝ) (n : ℕ) (m : Information) : Tape → ℝ :=
  dyadicReport n ∘ tapeMeasure[Y | m.val]

private theorem report_measurable (Y : Tape → ℝ) (n : ℕ) (m : Information) :
    Measurable[m.val] (report Y n m) :=
  (measurable_dyadicReport n).comp stronglyMeasurable_condExp.measurable

private noncomputable def heard (Y : Tape → ℝ) (n : ℕ) (m : Information) : Information :=
  ⟨MeasurableSpace.comap (report Y n m) inferInstance,
    (report_measurable Y n m).comap_le.trans m.2⟩

variable {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω)

/-- Each observer retains its past, reads its next private machine output and hears the other's
previous dyadic report. The common state space is the driving tape. -/
private noncomputable def information (Y : Tape → ℝ) : ℕ → Bool → Information
  | 0, b => signalInformation (if b then O.aliceMachine else O.bobMachine) 1
  | n + 1, b => (information Y n b ⊔
      signalInformation (if b then O.aliceMachine else O.bobMachine) (n + 2)) ⊔
      heard Y n (information Y n (!b))

/-- Information available after each private reading and public exchange. -/
noncomputable def reportFiltration (Y : Tape → ℝ) (b : Bool) : Filtration ℕ (inferInstance : MeasurableSpace Tape) where
  seq n := (O.information Y n b).val
  mono' := monotone_nat_of_le_succ fun _ => (le_sup_left.trans le_sup_left)
  le' n := (O.information Y n b).2

/-- Agreement with both private readouts and an explicit exchange protocol. -/
theorem ae_agreement_dyadicReports {Y : Tape → ℝ} {B : ℝ}
    (hY : AEStronglyMeasurable Y tapeMeasure) (hb : ∀ᵐ ω ∂tapeMeasure, ‖Y ω‖ ≤ B) :
    ∀ᵐ ω ∂tapeMeasure, Tendsto (fun n =>
      |tapeMeasure[Y | O.reportFiltration Y true n] ω -
        tapeMeasure[Y | O.reportFiltration Y false n] ω|) atTop (𝓝 0) := by
  let q := fun b n => report Y n (O.information Y n b)
  have self (b n) : StronglyMeasurable[O.reportFiltration Y b n] (q b n) :=
    (report_measurable _ _ _).stronglyMeasurable
  have hear (b : Bool) (n : ℕ) : StronglyMeasurable[O.reportFiltration Y (!b) (n+1)] (q b n) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.of_comap_le
    change (heard Y n (O.information Y n b)).val ≤ (_ ⊔ _) ⊔ (heard Y n (O.information Y n (!(!b)))).val
    simp only [Bool.not_not]
    exact le_sup_right
  have err (b n) : ∀ᵐ ω ∂tapeMeasure,
      |q b n ω - tapeMeasure[Y | O.reportFiltration Y b n] ω| ≤ (2⁻¹ : ℝ) ^ (n+1) :=
    ae_of_all _ fun _ => dyadicReport_error n _
  have lim : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ (n+1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).mul_const (2⁻¹ : ℝ)
  exact (ae_no_i_o_disagreement_of_refining_reports _ _ hY hb (q true) (q false) _ lim
    (self true) (hear true) (self false) (hear false) (err true) (err false)).mono fun _ h => h.1

end OntologicalWorld

/-- Alice observes the first bit repeatedly. Bob observes the independent tail of the driving tape. -/
def splitSignalWorld : OntologicalWorld Bool where
  world := ⟨id, fun _ _ h => h, Computable.id⟩
  alice p := p.map fun _ => p.headD false
  alice_mono := by
    rintro (_ | ⟨b,p⟩) _ ⟨t,rfl⟩
    · exact List.nil_prefix
    · simp [List.map_append]
      rw [List.replicate_add]
      exact List.prefix_append _ _
  alice_comp := by computable_tac
  locateB := List.drop 1
  locateB_mono := fun _ _ h => h.drop 1
  locateB_comp := by computable_tac

/-- Each private channel distinguishes a pair of histories the other identifies. -/
theorem splitSignalWorld_private_signals :
    splitSignalWorld.alice [false,false] = splitSignalWorld.alice [false,true] ∧
    splitSignalWorld.locateB [false,false] ≠ splitSignalWorld.locateB [false,true] ∧
    splitSignalWorld.locateB [false,false] = splitSignalWorld.locateB [true,false] ∧
    splitSignalWorld.alice [false,false] ≠ splitSignalWorld.alice [true,false] := by decide

theorem splitSignalWorld_dyadic_agreement {Y : Tape → ℝ} {B : ℝ}
    (hY : AEStronglyMeasurable Y tapeMeasure) (hb : ∀ᵐ ω ∂tapeMeasure, ‖Y ω‖ ≤ B) :
    ∀ᵐ ω ∂tapeMeasure, Tendsto (fun n =>
      |tapeMeasure[Y | splitSignalWorld.reportFiltration Y true n] ω -
        tapeMeasure[Y | splitSignalWorld.reportFiltration Y false n] ω|) atTop (𝓝 0) :=
  splitSignalWorld.ae_agreement_dyadicReports hY hb

open OntologicalWorld (signalInformation)

private theorem splitSignalWorld_take (ω : Tape) (n : ℕ) :
    ω.take (n + 1) = ω 0 :: (Tape.shift 1 ω).take n := by
  rw [Nat.add_comm, Tape.take_add]
  rfl

/-- Bob's finite tail reading is independent of the first bit, at every round. -/
private theorem splitSignalWorld_bob_indep (n : ℕ) :
    Indep (prefixFiltration 1) (signalInformation splitSignalWorld.bobMachine (n + 1)).val tapeMeasure := by
  rw [Indep_iff]
  rintro A _ hA ⟨Q, _, rfl⟩
  obtain ⟨P, rfl⟩ := measurableSet_prefixFiltration_iff.1 hA
  let S := {ω : Tape | ω.take n ∈ Q}
  have hS : MeasurableSet S := measurableSet_take_mem n Q
  have hb : (fun ω : Tape => splitSignalWorld.bobMachine.run (ω.take (n + 1))) ⁻¹' Q =
      Tape.shift 1 ⁻¹' S := by
    ext ω
    change (ω.take (n + 1)).drop 1 ∈ Q ↔ _
    rw [splitSignalWorld_take]
    rfl
  rw [hb, (measurePreserving_shift 1).measure_preimage hS.nullMeasurableSet]
  exact tapeMeasure_take_mem_and_shift_mem 1 P hS

/-- Every realized finite signal has positive probability. Two measurable versions of a
posterior on this information therefore agree everywhere if they agree almost surely. -/
private theorem eq_of_ae_eq_signalInformation (T : MonoMachine Bool) (n : ℕ) {f g : Tape → ℝ}
    (hf : StronglyMeasurable[(signalInformation T n).val] f)
    (hg : StronglyMeasurable[(signalInformation T n).val] g) (h : f =ᵐ[tapeMeasure] g) : f = g := by
  have hd : MeasurableSet[(signalInformation T n).val] {v | f v ≠ g v} := (hf.measurableSet_eq_fun hg).compl
  obtain ⟨S, _, he⟩ := hd
  funext ω
  by_contra hn
  have hc : {v : Tape | v.take n = ω.take n} ⊆ {v | f v ≠ g v} := by
    change ω ∈ {v | f v ≠ g v} at hn
    rw [← he] at hn ⊢
    intro v hv
    change T.run (v.take n) ∈ S
    rwa [show v.take n = ω.take n from hv]
  have hnull := measure_mono_null hc (ae_iff.1 h)
  rw [tapeMeasure_take_eq (Tape.length_take ω n)] at hnull
  exact pow_ne_zero n (by simp) hnull

/-- Without the reports, Alice knows the first bit and Bob retains its fair prior.
Their posterior gap is exactly one half simultaneously at all rounds. -/
theorem splitSignalWorld_disagreement_without_reports :
    let Y := (cyl [true]).indicator (1 : Tape → ℝ)
    ∀ (ω : Tape) (n : ℕ),
      |tapeMeasure[Y | (signalInformation splitSignalWorld.aliceMachine (n + 1)).val] ω -
        tapeMeasure[Y | (signalInformation splitSignalWorld.bobMachine (n + 1)).val] ω| = 1 / 2 := by
  intro Y ω n
  let A := signalInformation splitSignalWorld.aliceMachine (n + 1)
  let B := signalInformation splitSignalWorld.bobMachine (n + 1)
  have ha : MeasurableSet[A.val] (cyl [true]) := by
    refine ⟨{xs | xs.head? = some true}, trivial, ?_⟩
    ext ω
    change ((ω.take (n + 1)).map (fun _ => (ω.take (n + 1)).headD false)).head? = some true ↔
      ω.take 1 = [true]
    rw [splitSignalWorld_take]
    change some (ω 0) = some true ↔ [ω 0] = [true]
    simp
  have hE := measurableSet_cyl [true]
  have hA : tapeMeasure[Y | A.val] = Y := condExp_of_stronglyMeasurable A.2
    (stronglyMeasurable_const.indicator ha) ((integrable_const _).indicator hE)
  have hp : MeasurableSet[prefixFiltration 1] (cyl [true]) :=
    measurableSet_prefixFiltration_iff.2 ⟨{[true]}, rfl⟩
  have hB := condExp_indep_eq (prefixFiltration.le 1) B.2
    (f := Y) (stronglyMeasurable_const.indicator hp) (splitSignalWorld_bob_indep n)
  have hmean : ∫ ω, Y ω ∂tapeMeasure = 1 / 2 := by
    change ∫ ω, (cyl [true]).indicator (1 : Tape → ℝ) ω ∂tapeMeasure = _
    rw [integral_indicator_one hE, measureReal_def, cyl, tapeMeasure_take_eq (p := [true]) rfl]
    norm_num
  have hb := eq_of_ae_eq_signalInformation _ _ stronglyMeasurable_condExp stronglyMeasurable_const hB
  change |tapeMeasure[Y | A.val] ω - tapeMeasure[Y | B.val] ω| = _
  rw [hA, hb]
  change |Y ω - ∫ x, Y x ∂tapeMeasure| = _
  rw [hmean]
  by_cases hω : ω ∈ cyl [true] <;> norm_num [Y, hω]

/-- **Persistent disagreement (`private_filtrations_disagree_without_reports`)**: without public report
exchange, two Bayesian observers sharing the exact same prior `tapeMeasure` can permanently disagree
by `1 / 2` at *every* round `n` along every trajectory. -/
theorem private_filtrations_disagree_without_reports :
    ∃ (ℱ_A ℱ_B : Filtration ℕ (inferInstance : MeasurableSpace Tape)) (E : Set Tape),
      MeasurableSet E ∧
      ∀ ω : Tape, ∀ n : ℕ,
        |tapeMeasure[E.indicator (1 : Tape → ℝ) | ℱ_A n] ω -
            tapeMeasure[E.indicator (1 : Tape → ℝ) | ℱ_B n] ω| = 1 / 2 := by
  let first (T : MonoMachine Bool) : Filtration ℕ (inferInstance : MeasurableSpace Tape) :=
    ⟨fun _ => (signalInformation T 1).val, monotone_const, fun _ => (signalInformation T 1).2⟩
  exact ⟨first splitSignalWorld.aliceMachine, first splitSignalWorld.bobMachine, cyl [true],
    measurableSet_cyl _, fun ω _ => splitSignalWorld_disagreement_without_reports ω 0⟩

end IntersubjectiveCommunication

end SOA.Embedded

#print axioms SOA.Embedded.OntologicalWorld.ae_emergent_objective_reality
#print axioms SOA.Embedded.OntologicalWorld.ae_joint_world_sharing
#print axioms SOA.Embedded.OntologicalWorld.exists_simulates_bobMachine_le
#print axioms SOA.Embedded.probabilistic_zombie_lower_bound
#print axioms SOA.Embedded.complexity_lower_bound_of_agreement
#print axioms SOA.Embedded.one_step_zombie_breakdown
#print axioms SOA.Embedded.horizon_zombie_breakdown
#print axioms SOA.Embedded.meteoriteWorld_nonvacuous
#print axioms SOA.Embedded.thirdPersonLaw_eq_zero_of_never_survives
#print axioms SOA.Embedded.ae_shared_reports_no_i_o_disagreement
#print axioms SOA.Embedded.OntologicalWorld.PublicChannel.ae_intersubjective_public_prediction
#print axioms SOA.Embedded.meteoritePublicChannel_nonvacuous
#print axioms SOA.Embedded.integrable_sq_sub_of_ae_bdd
#print axioms SOA.Embedded.tendsto_l2_condExp_filtration
#print axioms SOA.Embedded.l2_disagreement_le_of_bounded_precision_reports
#print axioms SOA.Embedded.ae_no_i_o_disagreement_of_refining_reports
#print axioms SOA.Embedded.private_filtrations_disagree_without_reports
#print axioms SOA.Embedded.OntologicalWorld.ae_agreement_dyadicReports
#print axioms SOA.Embedded.splitSignalWorld_disagreement_without_reports
#print axioms SOA.Embedded.splitSignalWorld_dyadic_agreement
