import SOA.Solomonoff.Combinators
import SOA.Solomonoff.Muller.Emergence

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
  `O.SurvivesA ∩ O.SurvivesB` (when non-null), Alice's and Bob's first-person universal priors
  simultaneously merge with their respective third-person laws induced by the shared world `O`.
* `OntologicalWorld.exists_simulates_bobMachine_le`: world-plus-locator subadditivity: if `U_Ω`
  simulates `O.world` with program `wW` and `cB : Code` computes `O.locateB`, then `U` simulates
  `O.bobMachine` with a program of length at most `wW.length + V.KP cB + C`.
* `probabilistic_zombie_lower_bound`, `complexity_lower_bound_of_agreement` (**Observation 5.3,
  universal changeling lower bound**): for every universal `U` and prefix machine `V` on
  `List Bool`, there is `c : ℕ` independent of the ontological world `O` such that at *every*
  finite observer state `x` and bit `b`, even when `O` forbids `b` (`P₃ʳᵈ(b | x) = 0`), Bob's
  first-person chance satisfies `2⁻¹ ^ c * twoPowNeg (V.KP x) ≤ normCond U x b`. Objective-reality
  agreement to within `ε` therefore forces `(2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal ≤ ε`.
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
* `ae_shared_reports_no_i_o_disagreement`, `l2_disagreement_le_of_bounded_precision_reports`,
  `ae_no_i_o_disagreement_of_refining_reports`, `private_filtrations_disagree_without_reports`:
  asymptotic intersubjective agreement of `algPriorMeasure`-dominating and private-filtration
  Bayesian observers exchanging bounded-precision posterior reports of an event `E` (neither pair
  can disagree by `≥ ε` infinitely often along almost every trajectory), contrasted with permanent
  `|p_A - p_B| = 1/2` disagreement when no reports are exchanged.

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

namespace OntologicalWorld

variable {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω)

/-- Alice's induced third-person monotone machine `alice ∘ world.run`. -/
def aliceMachine : MonoMachine Bool where
  run p := O.alice (O.world.run p)
  mono p q hpq := O.alice_mono _ _ (O.world.mono p q hpq)
  comp := O.alice_comp.comp O.world.comp

/-- Bob's induced third-person monotone machine `locateB ∘ world.run`. -/
def bobMachine : MonoMachine Bool where
  run p := O.locateB (O.world.run p)
  mono p q hpq := O.locateB_mono _ _ (O.world.mono p q hpq)
  comp := O.locateB_comp.comp O.world.comp

/-- World trajectories along which Alice's observer state grows without bound. -/
def SurvivesA : Set Tape := {ω | O.aliceMachine.OutputsForever ω}

/-- World trajectories along which Bob's located observer state grows without bound. -/
def SurvivesB : Set Tape := {ω | O.bobMachine.OutputsForever ω}

/-- For any monotone machine `T : MonoMachine Bool`, the infinite-output event
`{ω | T.OutputsForever ω}` equals `⋂ m, ⋃ x ∈ words Bool m, Produces T x` and is measurable. -/
theorem measurableSet_outputsForever (T : MonoMachine Bool) :
    MeasurableSet {ω : Tape | T.OutputsForever ω} := by
  have heq : {ω : Tape | T.OutputsForever ω} =
      ⋂ m : ℕ, ⋃ x ∈ words Bool m, Produces T x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro h m
      obtain ⟨x, hxl, hx⟩ := h.exists_mem_produces m
      exact ⟨x, mem_words.2 hxl, hx⟩
    · intro h m
      obtain ⟨x, hx, k, hk⟩ := h m
      exact ⟨k, (mem_words.1 hx).symm.le.trans hk.length_le⟩
  rw [heq]
  exact MeasurableSet.iInter fun m =>
    Finset.measurableSet_biUnion _ fun x _ => measurableSet_produces T x

theorem measurableSet_survivesA : MeasurableSet O.SurvivesA :=
  measurableSet_outputsForever O.aliceMachine

theorem measurableSet_survivesB : MeasurableSet O.SurvivesB :=
  measurableSet_outputsForever O.bobMachine

/-- Alice's third-person conditional stream law on `Tape`, conditioned on `O.SurvivesA`. -/
noncomputable def aliceThirdPersonLaw : Measure Tape :=
  (tapeMeasure[|O.SurvivesA]).map O.aliceMachine.outSeq

/-- **Bob's third-person conditional stream law `P₃ʳᵈ`** on `Tape`: the distribution of Bob's
infinite observer stream `O.bobMachine.outSeq ω` conditioned on the positive-probability world
event `O.SurvivesB` where Bob's memory grows forever. -/
noncomputable def thirdPersonLaw : Measure Tape :=
  (tapeMeasure[|O.SurvivesB]).map O.bobMachine.outSeq

/-- Whenever Bob survives forever with positive probability in `O`, `O.thirdPersonLaw` is a
probability measure on infinite bit sequences. -/
theorem isProbabilityMeasure_thirdPersonLaw (hSurv : tapeMeasure O.SurvivesB ≠ 0) :
    IsProbabilityMeasure O.thirdPersonLaw := by
  have : IsProbabilityMeasure (tapeMeasure[|O.SurvivesB]) := cond_isProbabilityMeasure hSurv
  exact ⟨by
    rw [thirdPersonLaw, Measure.map_apply (measurable_outSeq O.bobMachine) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

theorem isProbabilityMeasure_aliceThirdPersonLaw (hSurv : tapeMeasure O.SurvivesA ≠ 0) :
    IsProbabilityMeasure O.aliceThirdPersonLaw := by
  have : IsProbabilityMeasure (tapeMeasure[|O.SurvivesA]) := cond_isProbabilityMeasure hSurv
  exact ⟨by
    rw [aliceThirdPersonLaw, Measure.map_apply (measurable_outSeq O.aliceMachine) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- On `O.SurvivesB`, the infinite output stream begins with `x` iff `O.bobMachine` produces `x`. -/
theorem survivesB_inter_preimage_cyl (x : List Bool) :
    O.SurvivesB ∩ O.bobMachine.outSeq ⁻¹' cyl x = O.SurvivesB ∩ Produces O.bobMachine x := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, cyl, Set.mem_ofPred_eq]
  refine and_congr_right fun hω => ?_
  obtain ⟨m, hm⟩ := hω x.length
  exact ⟨mem_produces_of_take_outSeq hm, take_outSeq_of_mem_produces⟩

theorem survivesA_inter_preimage_cyl (x : List Bool) :
    O.SurvivesA ∩ O.aliceMachine.outSeq ⁻¹' cyl x = O.SurvivesA ∩ Produces O.aliceMachine x := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, cyl, Set.mem_ofPred_eq]
  refine and_congr_right fun hω => ?_
  obtain ⟨m, hm⟩ := hω x.length
  exact ⟨mem_produces_of_take_outSeq hm, take_outSeq_of_mem_produces⟩

/-- Exact cylinder formula for `O.thirdPersonLaw`: the conditional probability given `O.SurvivesB`
that `O.bobMachine` produces `x`. -/
theorem thirdPersonLaw_cyl (x : List Bool) :
    O.thirdPersonLaw (cyl x) =
      (tapeMeasure O.SurvivesB)⁻¹ * tapeMeasure (O.SurvivesB ∩ Produces O.bobMachine x) := by
  rw [thirdPersonLaw, Measure.map_apply (measurable_outSeq O.bobMachine) (measurableSet_cyl x),
    cond_apply O.measurableSet_survivesB, survivesB_inter_preimage_cyl]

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
  rw [thirdPersonLaw, hcond, MonoMachine.law]

/-! ### Dominance and Multi-Observer Theorem 5.2 -/

/-- Cylinder upper bound: `tapeMeasure O.SurvivesB * O.thirdPersonLaw (cyl x) ≤ M O.bobMachine x`. -/
theorem mul_thirdPersonLaw_cyl_le_M (hSurv : tapeMeasure O.SurvivesB ≠ 0) (x : List Bool) :
    tapeMeasure O.SurvivesB * O.thirdPersonLaw (cyl x) ≤ M O.bobMachine x := by
  rw [thirdPersonLaw_cyl, ← mul_assoc,
    ENNReal.mul_inv_cancel hSurv (measure_ne_top _ _), one_mul, M]
  exact measure_mono Set.inter_subset_right

/-- If `U` simulates `O.bobMachine` after `w`, then `M U` dominates `O.thirdPersonLaw` on all
cylinders with constant `2⁻¹ ^ |w| * P(SurvivesB)`. -/
theorem dominates_thirdPersonLaw_cyl {U : MonoMachine Bool} {w : List Bool}
    (hs : Simulates U O.bobMachine w) (hSurv : tapeMeasure O.SurvivesB ≠ 0) (x : List Bool) :
    2⁻¹ ^ w.length * tapeMeasure O.SurvivesB * O.thirdPersonLaw (cyl x) ≤ M U x := by
  calc 2⁻¹ ^ w.length * tapeMeasure O.SurvivesB * O.thirdPersonLaw (cyl x)
      = 2⁻¹ ^ w.length * (tapeMeasure O.SurvivesB * O.thirdPersonLaw (cyl x)) := mul_assoc _ _ _
    _ ≤ 2⁻¹ ^ w.length * M O.bobMachine x :=
      mul_le_mul_right (O.mul_thirdPersonLaw_cyl_le_M hSurv x) _
    _ ≤ M U x := hs.dominates x

/-- Real-valued cylinder dominance of `prefixMass O.thirdPersonLaw` by `M U`. -/
theorem toReal_dominates_thirdPersonLaw {U : MonoMachine Bool} {w : List Bool}
    (hs : Simulates U O.bobMachine w) (hSurv : tapeMeasure O.SurvivesB ≠ 0) (x : List Bool) :
    ((2⁻¹ : ℝ) ^ w.length * tapeMeasure.real O.SurvivesB) * prefixMass O.thirdPersonLaw x ≤
      (M U x).toReal := by
  have := O.isProbabilityMeasure_thirdPersonLaw hSurv
  have h := ENNReal.toReal_mono (M_ne_top U x) (O.dominates_thirdPersonLaw_cyl hs hSurv x)
  simpa [prefixMass_eq, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv] using h

/-- Measure-level dominance: `(2⁻¹ ^ |w| * tapeMeasure O.SurvivesB) • O.thirdPersonLaw ≤ algPriorMeasure U`. -/
theorem smul_thirdPersonLaw_le_algPriorMeasure {U : MonoMachine Bool} (hU : Universal U)
    {w : List Bool} (hs : Simulates U O.bobMachine w) (hSurv : tapeMeasure O.SurvivesB ≠ 0) :
    (2⁻¹ ^ w.length * tapeMeasure O.SurvivesB) • O.thirdPersonLaw ≤ algPriorMeasure U := by
  have := O.isProbabilityMeasure_thirdPersonLaw hSurv
  refine smul_le_of_cyl_le (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) fun x => ?_
  rw [hU.algPriorMeasure_cyl]
  exact (O.dominates_thirdPersonLaw_cyl hs hSurv x).trans (M_le_algPrior U x)

/-- Absolute continuity of Bob's conditional third-person law with respect to `algPriorMeasure U`. -/
theorem thirdPersonLaw_absolutelyContinuous {U : MonoMachine Bool} (hU : Universal U)
    (hSurv : tapeMeasure O.SurvivesB ≠ 0) :
    O.thirdPersonLaw ≪ algPriorMeasure U := by
  obtain ⟨w, hw⟩ := hU O.bobMachine
  have hc : (2⁻¹ : ℝ≥0∞) ^ w.length * tapeMeasure O.SurvivesB ≠ 0 :=
    mul_ne_zero (by simp) hSurv
  exact (Measure.absolutelyContinuous_smul hc).trans
    (Measure.absolutelyContinuous_of_le (O.smul_thirdPersonLaw_le_algPriorMeasure hU hw hSurv))

/-- **Real Multi-Observer Theorem 5.2 (`ae_emergent_objective_reality`)** (Müller 2020, §5.1,
generalised to positive-probability survival events `tapeMeasure O.SurvivesB ≠ 0`).
Let `O : OntologicalWorld Ω` be an evolving computational world with Alice's perspective `O.alice`
and Bob's observer-locator `O.locateB`, and let `U` be a universal monotone machine simulating
`O.bobMachine` after a program `w`. Whenever `tapeMeasure O.SurvivesB ≠ 0`:
1. Along `O.thirdPersonLaw`-almost every Bob trajectory `z`, both `(M U ·).toReal` and Bob's
   first-person algorithmic prior `(algPrior U ·).toReal` merge with `prefixMass O.thirdPersonLaw`
   uniformly over continuations of *every* horizon `k` (`MergesAlong`), and `algPriorMeasure U`
   merges with `O.thirdPersonLaw` in conditional total variation (`condVariation`);
2. Under Bob's first-person measure `algPriorMeasure U` itself, there is a measurable set `S` of
   streams of probability at least `2⁻¹ ^ w.length * tapeMeasure O.SurvivesB` on every element of
   which both uniform multi-horizon merging and total-variation merging hold. -/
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
          atTop (𝓝 0)) := by
  have := O.isProbabilityMeasure_thirdPersonLaw hSurv
  have hSpos : 0 < tapeMeasure.real O.SurvivesB :=
    ENNReal.toReal_pos hSurv (measure_ne_top _ _)
  have hc : 0 < (2⁻¹ : ℝ) ^ w.length * tapeMeasure.real O.SurvivesB :=
    mul_pos (by positivity) hSpos
  have hdomM : ∀ x, ((2⁻¹ : ℝ) ^ w.length * tapeMeasure.real O.SurvivesB) *
      prefixMass O.thirdPersonLaw x ≤ (M U x).toReal :=
    O.toReal_dominates_thirdPersonLaw hs hSurv
  have hdomP : ∀ x, ((2⁻¹ : ℝ) ^ w.length * tapeMeasure.real O.SurvivesB) *
      prefixMass O.thirdPersonLaw x ≤ (algPrior U x).toReal :=
    fun x => (hdomM x).trans (toReal_M_le_algPrior U x)
  have hmM := ae_mergesAlong (isBitSemimeasure_M U) hc hdomM
  have hmP := ae_mergesAlong (isBitSemimeasure_algPrior U) hc hdomP
  have htv := ae_tendsto_condVariation (O.thirdPersonLaw_absolutelyContinuous hU hSurv)
  have hae := hmM.and (hmP.and htv)
  refine ⟨hae, ?_⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Nᶜ, hNm.compl, ?_, fun z hz => not_not.1 fun h => hz (hN h)⟩
  have h1 : O.thirdPersonLaw Nᶜ = 1 := by
    rw [measure_compl hNm (measure_ne_top _ _), hN0, measure_univ, tsub_zero]
  have hle := O.smul_thirdPersonLaw_le_algPriorMeasure hU hs hSurv Nᶜ
  rwa [smul_apply, smul_eq_mul, h1, mul_one] at hle

/-- **Joint World Sharing (`ae_joint_world_sharing`)**: on `tapeMeasure`-almost every world
trajectory `ω ∈ O.SurvivesA ∩ O.SurvivesB` (assuming both survival events have positive measure),
Alice's first-person universal prior along `O.aliceMachine.outSeq ω` merges with
`O.aliceThirdPersonLaw` AND Bob's first-person universal prior along `O.bobMachine.outSeq ω`
merges with `O.thirdPersonLaw` simultaneously on the same world trajectory `ω`. -/
theorem ae_joint_world_sharing {U : MonoMachine Bool} (hU : Universal U)
    (hSurvA : tapeMeasure O.SurvivesA ≠ 0) (hSurvB : tapeMeasure O.SurvivesB ≠ 0) :
    ∀ᵐ ω ∂tapeMeasure, ω ∈ O.SurvivesA ∩ O.SurvivesB →
      (MergesAlong (fun x => (algPrior U x).toReal)
        (prefixMass O.aliceThirdPersonLaw) (O.aliceMachine.outSeq ω) ∧
       Tendsto (fun n => condVariation O.aliceThirdPersonLaw (algPriorMeasure U)
        ((O.aliceMachine.outSeq ω).take n)) atTop (𝓝 0)) ∧
      (MergesAlong (fun x => (algPrior U x).toReal)
        (prefixMass O.thirdPersonLaw) (O.bobMachine.outSeq ω) ∧
       Tendsto (fun n => condVariation O.thirdPersonLaw (algPriorMeasure U)
        ((O.bobMachine.outSeq ω).take n)) atTop (𝓝 0)) := by
  obtain ⟨wB, hwB⟩ := hU O.bobMachine
  have hB := (O.ae_emergent_objective_reality hU hwB hSurvB).1
  let swapO : OntologicalWorld Ω :=
    { world := O.world
      alice := O.locateB
      alice_mono := O.locateB_mono
      alice_comp := O.locateB_comp
      locateB := O.alice
      locateB_mono := O.alice_mono
      locateB_comp := O.alice_comp }
  obtain ⟨wA, hwA⟩ := hU swapO.bobMachine
  have hA := (swapO.ae_emergent_objective_reality hU hwA hSurvA).1
  have pull : ∀ (E : Set Tape) (hE : MeasurableSet E)
      (T : MonoMachine Bool) (P : Tape → Prop),
      (∀ᵐ z ∂((tapeMeasure[|E]).map T.outSeq), P z) →
      ∀ᵐ ω ∂tapeMeasure, ω ∈ E → P (T.outSeq ω) := by
    intro E hE T P hp
    have hp' : ∀ᵐ ω ∂(tapeMeasure[|E]), P (T.outSeq ω) :=
      ae_of_ae_map (measurable_outSeq T).aemeasurable hp
    rw [ae_iff, cond_apply hE, mul_eq_zero] at hp'
    have hinter : tapeMeasure (E ∩ {ω | ¬ P (T.outSeq ω)}) = 0 :=
      hp'.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hinter
    simp only [Set.mem_ofPred_eq, not_imp] at hω
    exact hω
  have hA_goal : ∀ᵐ z ∂((tapeMeasure[|O.SurvivesA]).map O.aliceMachine.outSeq),
      MergesAlong (fun x => (algPrior U x).toReal) (prefixMass O.aliceThirdPersonLaw) z ∧
      Tendsto (fun n => condVariation O.aliceThirdPersonLaw (algPriorMeasure U) (z.take n))
        atTop (𝓝 0) :=
    hA.mono fun z hz => ⟨hz.2.1, hz.2.2⟩
  have hB_goal : ∀ᵐ z ∂((tapeMeasure[|O.SurvivesB]).map O.bobMachine.outSeq),
      MergesAlong (fun x => (algPrior U x).toReal) (prefixMass O.thirdPersonLaw) z ∧
      Tendsto (fun n => condVariation O.thirdPersonLaw (algPriorMeasure U) (z.take n))
        atTop (𝓝 0) :=
    hB.mono fun z hz => ⟨hz.2.1, hz.2.2⟩
  have hA' := pull O.SurvivesA O.measurableSet_survivesA O.aliceMachine _ hA_goal
  have hB' := pull O.SurvivesB O.measurableSet_survivesB O.bobMachine _ hB_goal
  filter_upwards [hA', hB'] with ω hωA hωB hmem
  exact ⟨hωA hmem.1, hωB hmem.2⟩

end OntologicalWorld

/-! ### World + Locator Complexity Subadditivity (`K(W, locateB) ≤ K(W) + KP(locateB) + O(1)`) -/

section WorldLocatorAdapter

variable {Ω : Type} [Primcodable Ω]

/-- Evaluate locator code `cB` for `|r|` steps on `U_Ω.run (r.take (unpair |r|).1)`. -/
def locatorCand (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) : Option (List Bool) :=
  (Code.evaln r.length cB (encode (U_Ω.run (r.take r.length.unpair.1)))).bind
    (decode (α := List Bool))

/-- Monotonically adopt a new locator output only if it extends `out`. -/
def locatorSimStep (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) (out : List Bool) :
    List Bool :=
  Option.casesOn (locatorCand U_Ω cB r) out fun y =>
    bif (decide (y.take out.length = out) && decide (out.length ≤ y.length)) then y else out

/-- Run `locatorSimStep` on prefixes `r.take 1, …, r.take k`. -/
def locatorStreamAux (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => locatorSimStep U_Ω cB (r.take (k + 1)) (locatorStreamAux U_Ω cB r k)

/-- Run `locatorStreamAux` across all prefixes of `r`. -/
def locatorStream (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) : List Bool :=
  locatorStreamAux U_Ω cB r r.length

/-- Adapter run function: first decode a locator `Code` from `p` via `V`, then stream
`locatorStream U_Ω cB` on the remaining bits `p.drop (V.idx p)`. -/
noncomputable def adapterRun (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) (p : List Bool) :
    List Bool :=
  match V.cand p (V.idx p) with
  | none => []
  | some cB => locatorStream U_Ω cB (p.drop (V.idx p))

theorem locatorSimStep_extends (U_Ω : MonoMachine Ω) (cB : Code) (r out : List Bool) :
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

theorem locatorStreamAux_mono (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) {k m : ℕ}
    (hkm : k ≤ m) : locatorStreamAux U_Ω cB r k <+: locatorStreamAux U_Ω cB r m := by
  induction m, hkm using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (locatorSimStep_extends U_Ω cB _ _)

theorem locatorStreamAux_append (U_Ω : MonoMachine Ω) (cB : Code) (r t : List Bool) :
    ∀ {k : ℕ}, k ≤ r.length → locatorStreamAux U_Ω cB (r ++ t) k = locatorStreamAux U_Ω cB r k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [locatorStreamAux, List.take_append_of_le_length hk,
      locatorStreamAux_append U_Ω cB r t (Nat.le_of_succ_le hk)]

theorem locatorStream_mono (U_Ω : MonoMachine Ω) (cB : Code) {r r' : List Bool} (h : r <+: r') :
    locatorStream U_Ω cB r <+: locatorStream U_Ω cB r' := by
  obtain ⟨t, rfl⟩ := h
  unfold locatorStream
  rw [← locatorStreamAux_append U_Ω cB r t le_rfl, List.length_append]
  exact locatorStreamAux_mono U_Ω cB (r ++ t) (Nat.le_add_right _ _)

theorem locatorStream_concat (U_Ω : MonoMachine Ω) (cB : Code) (r : List Bool) (b : Bool) :
    locatorStream U_Ω cB (r ++ [b]) =
      locatorSimStep U_Ω cB (r ++ [b]) (locatorStream U_Ω cB r) := by
  unfold locatorStream
  have hlen : (r ++ [b]).length = r.length + 1 := by simp
  rw [hlen, locatorStreamAux, ← hlen, List.take_length,
    locatorStreamAux_append U_Ω cB r [b] le_rfl]

theorem adapterRun_mono (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) (p p' : List Bool)
    (hpp : p <+: p') : adapterRun U_Ω V p <+: adapterRun U_Ω V p' := by
  unfold adapterRun
  rcases h : V.cand p (V.idx p) with - | cB
  · exact List.nil_prefix
  · have hj : V.idx p ≤ p.length := Nat.findGreatest_le _
    have hcand' : V.cand p' (V.idx p) = some cB := V.cand_mono hj hpp h
    have hs' : (V.cand p' (V.idx p')).isSome :=
      Nat.findGreatest_spec (P := fun j => (V.cand p' j).isSome) (hj.trans hpp.length_le)
        (by simp [hcand'])
    obtain ⟨cB', hcB'⟩ := Option.isSome_iff_exists.1 hs'
    have hidx : V.idx p' = V.idx p :=
      V.cand_unique (Nat.findGreatest_le _) (hj.trans hpp.length_le) hcB' hcand'
    have hcand'' : V.cand p' (V.idx p') = some cB := hidx ▸ hcand'
    rw [hcand'', hidx]
    obtain ⟨t, rfl⟩ := hpp
    rw [List.drop_append_of_le_length hj]
    exact locatorStream_mono U_Ω cB (List.prefix_append _ _)

private theorem locatorCand_computable (U_Ω : MonoMachine Ω) :
    Computable₂ (locatorCand U_Ω) := by
  unfold locatorCand
  have hr : Computable fun a : Code × List Bool => a.2 := Computable.snd
  have hlen : Computable fun a : Code × List Bool => a.2.length :=
    Computable.list_length.comp hr
  have htake : Computable fun a : Code × List Bool => a.2.take a.2.length.unpair.1 :=
    Primrec.list_take.to_comp.comp (Computable.fst.comp (Computable.unpair.comp hlen)) hr
  have hu : Computable fun a : Code × List Bool =>
      encode (U_Ω.run (a.2.take a.2.length.unpair.1)) :=
    Computable.encode.comp (U_Ω.comp.comp htake)
  exact (Computable.option_bind
    (Code.primrec_evaln.to_comp.comp ((hlen.pair Computable.fst).pair hu))
    (Computable.decode.comp Computable.snd).to₂).to₂

private theorem locatorSimStep_computable (U_Ω : MonoMachine Ω) :
    Computable fun a : Code × List Bool × List Bool =>
      locatorSimStep U_Ω a.1 a.2.1 a.2.2 := by
  unfold locatorSimStep
  have hout : Computable fun a : Code × List Bool × List Bool => a.2.2 :=
    Computable.snd.comp Computable.snd
  have hc : Computable fun a : Code × List Bool × List Bool => locatorCand U_Ω a.1 a.2.1 :=
    (locatorCand_computable U_Ω).comp Computable.fst (Computable.fst.comp Computable.snd)
  have hbranch : Computable fun b : (Code × List Bool × List Bool) × List Bool =>
      bif (decide (b.2.take b.1.2.2.length = b.1.2.2) &&
        decide (b.1.2.2.length ≤ b.2.length)) then b.2 else b.1.2.2 := by
    have hy : Computable fun b : (Code × List Bool × List Bool) × List Bool => b.2 :=
      Computable.snd
    have ho : Computable fun b : (Code × List Bool × List Bool) × List Bool => b.1.2.2 :=
      hout.comp Computable.fst
    have hcond : Computable fun b : (Code × List Bool × List Bool) × List Bool =>
        decide (b.2.take b.1.2.2.length = b.1.2.2) && decide (b.1.2.2.length ≤ b.2.length) :=
      Primrec.and.to_comp.comp
        (Primrec.eq.decide.to_comp.comp
          (Primrec.list_take.to_comp.comp (Computable.list_length.comp ho) hy) ho)
        (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp ho)
          (Computable.list_length.comp hy))
    exact Computable.cond hcond hy ho
  exact Computable.option_casesOn hc hout hbranch.to₂

private theorem locatorStream_computable (U_Ω : MonoMachine Ω) :
    Computable₂ (locatorStream U_Ω) := by
  have hstep : Computable₂ fun (a : Code × List Bool) (s : ℕ × List Bool) =>
      locatorSimStep U_Ω a.1 (a.2.take (s.1 + 1)) s.2 := by
    have hcB : Computable fun x : (Code × List Bool) × ℕ × List Bool => x.1.1 :=
      Computable.fst.comp Computable.fst
    have hr : Computable fun x : (Code × List Bool) × ℕ × List Bool =>
        x.1.2.take (x.2.1 + 1) :=
      Primrec.list_take.to_comp.comp
        (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst)
    have ho : Computable fun x : (Code × List Bool) × ℕ × List Bool => x.2.2 :=
      Computable.snd.comp Computable.snd
    exact ((locatorSimStep_computable U_Ω).comp (hcB.pair (hr.pair ho))).to₂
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

theorem adapterRun_computable (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) :
    Computable (adapterRun U_Ω V) := by
  have hidx : Computable V.idx :=
    (Primrec.nat_findGreatest Primrec.list_length
      (Primrec.primrecPred ((Primrec.option_isSome.comp V.cand_primrec).of_eq fun _ => by simp))).to_comp
  have hvcand : Computable fun p : List Bool => V.cand p (V.idx p) :=
    V.cand_primrec.to_comp.comp (Computable.id.pair hidx)
  have hbody : Computable fun pc : List Bool × Code =>
      locatorStream U_Ω pc.2 (pc.1.drop (V.idx pc.1)) :=
    (locatorStream_computable U_Ω).comp Computable.snd
      (Primrec.list_drop.to_comp.comp (hidx.comp Computable.fst) Computable.fst)
  refine (Computable.option_casesOn hvcand (Computable.const []) hbody.to₂).of_eq fun p => ?_
  unfold adapterRun
  rcases V.cand p (V.idx p) <;> rfl

/-- Universal adapter machine combining a `PrefixMachine Code` for locator programs with a
monotone world machine `U_Ω`. -/
noncomputable def worldLocatorAdapter (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) :
    MonoMachine Bool where
  run := adapterRun U_Ω V
  mono := adapterRun_mono U_Ω V
  comp := adapterRun_computable U_Ω V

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
    unfold locatorCand
    rw [hlen, hun, hq, Option.mem_def.1 (Code.evaln_mono (by omega) hs),
      Option.bind_some, encodek]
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
    have hs : (V.cand ((Tape.prepend q θ).take (q.length + m))
        (V.idx ((Tape.prepend q θ).take (q.length + m)))).isSome :=
      Nat.findGreatest_spec (P := fun j =>
        (V.cand ((Tape.prepend q θ).take (q.length + m)) j).isSome) hj (by simp [hc])
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hs
    have hidx : V.idx ((Tape.prepend q θ).take (q.length + m)) = q.length :=
      V.cand_unique (Nat.findGreatest_le _) hj hy' hc
    change adapterRun U_Ω V _ = _
    unfold adapterRun
    rw [hidx, hc, Tape.take_prepend_add, List.drop_left]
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
such that whenever `U_Ω` simulates `O.world` with program `wW` and `cB : Code` computes `O.locateB`
with finite `V`-complexity, `U` simulates `O.bobMachine` with a program `w` satisfying
`(w.length : ℕ∞) ≤ wW.length + V.KP cB + C`. -/
theorem OntologicalWorld.exists_simulates_bobMachine_le {U : MonoMachine Bool} (hU : Universal U)
    (U_Ω : MonoMachine Ω) (V : PrefixMachine Code) :
    ∃ C : ℕ, ∀ (O : OntologicalWorld Ω) (wW : List Bool) (cB : Code),
      Simulates U_Ω O.world wW →
      (∀ u : List Ω, cB.eval (encode u) = Part.some (encode (O.locateB u))) →
      V.KP cB ≠ ⊤ →
      ∃ w : List Bool, Simulates U O.bobMachine w ∧
        (w.length : ℕ∞) ≤ (wW.length : ℕ∞) + V.KP cB + C := by
  obtain ⟨c₀, hc₀⟩ := hU (worldLocatorAdapter U_Ω V)
  refine ⟨c₀.length, fun O wW cB hwW hcB hKP => ?_⟩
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
  comp := by
    have hhead : Computable fun p : List Bool => (V.toMono.run p).head? :=
      Primrec.list_head?.to_comp.comp V.toMono.comp
    exact Computable.option_casesOn hhead (Computable.const [])
      (Computable.list_append.comp Computable.snd (Computable.const [b])).to₂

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

/-- One-step conditional cylinder identity for `algPriorMeasure U`. -/
theorem algPriorMeasure_cond_cyl_singleton {U : MonoMachine Bool} (hU : Universal U)
    (x : List Bool) (b : Bool) :
    (algPriorMeasure U)[|cyl x] (cyl (x ++ [b])) = normCond U x b := by
  have hx0 : algPrior U x ≠ 0 := (hU.M_pos x).trans_le (M_le_algPrior U x) |>.ne'
  have hxtop : algPrior U x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (algPrior_le_one U x)
  rw [cond_apply (measurableSet_cyl x), Set.inter_eq_right.2 (cyl_append_subset x [b]),
    hU.algPriorMeasure_cyl, hU.algPriorMeasure_cyl, algPrior_append_singleton,
    ← mul_assoc, ENNReal.inv_mul_cancel hx0 hxtop, one_mul]

/-- **Observation 5.3a: Universal Changeling Lower Bound (`probabilistic_zombie_lower_bound`)**.
For every universal machine `U : MonoMachine Bool` and prefix machine `V : PrefixMachine (List Bool)`,
there is a constant `c : ℕ` (depending ONLY on `U` and `V`, completely independent of any external
world `O`) such that for every observer state `x : List Bool` and every continuation bit `b : Bool`:
`2⁻¹ ^ c * twoPowNeg (V.KP x) ≤ SOA.Solomonoff.cond U x [b]` and
`2⁻¹ ^ c * twoPowNeg (V.KP x) ≤ normCond U x b`.
In particular, if an ontological world `O` forbids `b` after `x`
(`O.thirdPersonLaw[|cyl x] (cyl (x ++ [b])) = 0`), Bob's conditional total-variation divergence
from `O.thirdPersonLaw` at state `x` is at least `(2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal`. -/
theorem probabilistic_zombie_lower_bound {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ (x : List Bool) (b : Bool),
      2⁻¹ ^ c * twoPowNeg (V.KP x) ≤ SOA.Solomonoff.cond U x [b] ∧
      2⁻¹ ^ c * twoPowNeg (V.KP x) ≤ normCond U x b ∧
      ∀ {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω),
        O.thirdPersonLaw[|cyl x] (cyl (x ++ [b])) = 0 →
        (2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal ≤
          condVariation O.thirdPersonLaw (algPriorMeasure U) x := by
  obtain ⟨w₀, hw₀⟩ := hU (changelingMachine V false)
  obtain ⟨w₁, hw₁⟩ := hU (changelingMachine V true)
  refine ⟨max w₀.length w₁.length, fun x b => ?_⟩
  have hM : 2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x) ≤ M U (x ++ [b]) := by
    cases b
    · calc 2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x)
          ≤ 2⁻¹ ^ w₀.length * twoPowNeg (V.KP x) :=
            mul_le_mul_left (pow_le_pow_right_of_le_one' (by norm_num) (le_max_left _ _)) _
        _ ≤ 2⁻¹ ^ w₀.length * M (changelingMachine V false) (x ++ [false]) :=
            mul_le_mul_right (twoPowNeg_KP_le_M_changelingMachine V x false) _
        _ ≤ M U (x ++ [false]) := hw₀.dominates _
    · calc 2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x)
          ≤ 2⁻¹ ^ w₁.length * twoPowNeg (V.KP x) :=
            mul_le_mul_left (pow_le_pow_right_of_le_one' (by norm_num) (le_max_right _ _)) _
        _ ≤ 2⁻¹ ^ w₁.length * M (changelingMachine V true) (x ++ [true]) :=
            mul_le_mul_right (twoPowNeg_KP_le_M_changelingMachine V x true) _
        _ ≤ M U (x ++ [true]) := hw₁.dominates _
  have hcond : 2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x) ≤
      SOA.Solomonoff.cond U x [b] := by
    rw [SOA.Solomonoff.cond]
    calc 2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x)
        = (2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x)) / 1 := (div_one _).symm
      _ ≤ M U (x ++ [b]) / 1 := ENNReal.div_le_div_right hM 1
      _ ≤ M U (x ++ [b]) / M U x := ENNReal.div_le_div_left (M_le_one U x) _
  have hnorm : 2⁻¹ ^ max w₀.length w₁.length * twoPowNeg (V.KP x) ≤ normCond U x b :=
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
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using hreal.trans htv

/-- **Complexity Necessary Condition for Objective Reality (`complexity_lower_bound_of_agreement`)**.
If an ontological world `O` forbids a bit `b` at observer state `x` and `condVariation` between
`O.thirdPersonLaw` and `algPriorMeasure U` at `x` is at most `ε`, then `x`'s prefix complexity
must be large enough that `(2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal ≤ ε`. -/
theorem complexity_lower_bound_of_agreement {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ {Ω : Type} [Primcodable Ω] (O : OntologicalWorld Ω) (x : List Bool) (b : Bool)
      (ε : ℝ),
      O.thirdPersonLaw[|cyl x] (cyl (x ++ [b])) = 0 →
      condVariation O.thirdPersonLaw (algPriorMeasure U) x ≤ ε →
      (2⁻¹ : ℝ) ^ c * (twoPowNeg (V.KP x)).toReal ≤ ε := by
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
      comp := Computable.list_append.comp (Computable.const pref)
        (computable_list_map (Computable.const true)) }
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
      comp := by
        have hstep : Computable₂ fun (a : List Bool) (s : ℕ × List (Bool × Bool)) =>
            s.2 ++ Option.casesOn ((a.drop 1)[s.1]?) [] fun b => [(a.getD 0 false, b)] := by
          have ha : Computable fun x : List Bool × ℕ × List (Bool × Bool) => x.1 := Computable.fst
          have hk : Computable fun x : List Bool × ℕ × List (Bool × Bool) => x.2.1 :=
            Computable.fst.comp Computable.snd
          have hacc : Computable fun x : List Bool × ℕ × List (Bool × Bool) => x.2.2 :=
            Computable.snd.comp Computable.snd
          have hdrop : Computable fun x : List Bool × ℕ × List (Bool × Bool) => x.1.drop 1 :=
            Primrec.list_drop.to_comp.comp (Computable.const 1) ha
          have h0 : Computable fun x : List Bool × ℕ × List (Bool × Bool) => x.1.getD 0 false :=
            (Primrec.list_getD false).to_comp.comp ha (Computable.const 0)
          have hsome : Computable fun y : (List Bool × ℕ × List (Bool × Bool)) × Bool =>
              [(y.1.1.getD 0 false, y.2)] :=
            Computable.list_cons.comp ((h0.comp Computable.fst).pair Computable.snd)
              (Computable.const [])
          exact (Computable.list_append.comp hacc
            (Computable.option_casesOn (Computable.list_getElem?.comp hdrop hk)
              (Computable.const []) hsome.to₂)).to₂
        have hlen : Computable fun a : List Bool => (a.drop 1).length :=
          Computable.list_length.comp (Primrec.list_drop.to_comp.comp (Computable.const 1)
            Computable.id)
        refine (Computable.nat_rec hlen (Computable.const []) hstep).of_eq fun p => ?_
        suffices ∀ k, Nat.rec (motive := fun _ => List (Bool × Bool)) []
            (fun k acc => acc ++ Option.casesOn ((p.drop 1)[k]?) []
              fun b => [(p.getD 0 false, b)]) k =
            ((p.drop 1).take k).map fun b => (p.getD 0 false, b) by
          have h := this (p.drop 1).length
          rwa [List.take_length] at h
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.take_add_one, List.map_append, ← ih]
          change _ ++ _ = _
          congr 1
          rcases (p.drop 1)[k]? with - | b <;> rfl }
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
  locateB_comp := by
    have hflag : Computable fun u : List (Bool × Bool) => (u.getD 0 (false, false)).1 :=
      Computable.fst.comp ((Primrec.list_getD (false, false)).to_comp.comp Computable.id
        (Computable.const 0))
    exact Computable.cond hflag (computable_list_map Computable.snd) (Computable.const [])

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
  have hjoint := meteoriteWorld.ae_joint_world_sharing (universalMachine_universal Bool)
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
  rw [OntologicalWorld.thirdPersonLaw, hempty, cond_empty, Measure.map_zero]
  simp

end NonVacuity

/-! ### Interactive Physical Communication & Intersubjective Agreement -/

section IntersubjectiveCommunication

/-- Symmetry of conditional total variation `condVariation`. -/
theorem condVariation_symm (P Q : Measure Tape) (x : List Bool) :
    condVariation P Q x = condVariation Q P x := by
  unfold condVariation
  refine congrArg sSup (Set.ext fun r => ?_)
  simp only [Set.mem_range]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, by rw [← hA, abs_sub_comm]⟩,
    fun ⟨A, hA⟩ => ⟨A, by rw [← hA, abs_sub_comm]⟩⟩

/-- Triangle inequality for conditional total variation `condVariation`. -/
theorem condVariation_triangle (P Q₁ Q₂ : Measure Tape) (x : List Bool) :
    condVariation Q₁ Q₂ x ≤ condVariation P Q₁ x + condVariation P Q₂ x := by
  have hnonneg : 0 ≤ condVariation P Q₁ x + condVariation P Q₂ x :=
    add_nonneg (condVariation_nonneg P Q₁ x) (condVariation_nonneg P Q₂ x)
  refine Real.iSup_le (fun A => ?_) hnonneg
  calc |Q₁[|cyl x].real A.1 - Q₂[|cyl x].real A.1|
      ≤ |P[|cyl x].real A.1 - Q₁[|cyl x].real A.1| +
          |P[|cyl x].real A.1 - Q₂[|cyl x].real A.1| := by
        rw [abs_sub_comm (P[|cyl x].real A.1) (Q₁[|cyl x].real A.1)]
        exact abs_sub_le _ _ _
    _ ≤ condVariation P Q₁ x + condVariation P Q₂ x :=
        add_le_add (abs_cond_sub_le_condVariation A.2) (abs_cond_sub_le_condVariation A.2)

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

/-- Alice's composite monotone machine for the public transcript. -/
def alicePublicMachine : MonoMachine Bool where
  run p := C.fromAlice (O.aliceMachine.run p)
  mono p q hpq := C.fromAlice_mono _ _ (O.aliceMachine.mono p q hpq)
  comp := C.fromAlice_comp.comp O.aliceMachine.comp

/-- Bob's composite monotone machine for the public transcript. -/
def bobPublicMachine : MonoMachine Bool where
  run p := C.fromBob (O.bobMachine.run p)
  mono p q hpq := C.fromBob_mono _ _ (O.bobMachine.mono p q hpq)
  comp := C.fromBob_comp.comp O.bobMachine.comp

/-- Event of world trajectories on which Alice, Bob, and their shared public communication channel
all grow without bound. -/
def SurvivesPublic : Set Tape :=
  (O.SurvivesA ∩ O.SurvivesB) ∩ {ω | C.publicMachine.OutputsForever ω}

theorem measurableSet_survivesPublic : MeasurableSet C.SurvivesPublic :=
  ((measurableSet_survivesA O).inter (measurableSet_survivesB O)).inter
    (measurableSet_outputsForever C.publicMachine)

/-- Third-person conditional law of the public communication/report stream given `SurvivesPublic`. -/
noncomputable def publicLaw : Measure Tape :=
  Measure.map C.publicMachine.outSeq (tapeMeasure[|C.SurvivesPublic])

theorem isProbabilityMeasure_publicLaw (hSurv : tapeMeasure C.SurvivesPublic ≠ 0) :
    IsProbabilityMeasure C.publicLaw := by
  have : IsProbabilityMeasure (tapeMeasure[|C.SurvivesPublic]) :=
    cond_isProbabilityMeasure hSurv
  exact ⟨by
    rw [publicLaw, Measure.map_apply (measurable_outSeq C.publicMachine) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

theorem outSeq_alice_eq_public {ω : Tape} (hω : ω ∈ C.SurvivesPublic) :
    C.alicePublicMachine.outSeq ω = C.publicMachine.outSeq ω := by
  have hrun : ∀ n, C.alicePublicMachine.run (ω.take n) = C.publicMachine.run (ω.take n) :=
    fun n => C.alice_reads_public ω hω.1 n
  funext k
  unfold MonoMachine.outSeq
  simp_rw [hrun]

theorem outSeq_bob_eq_public {ω : Tape} (hω : ω ∈ C.SurvivesPublic) :
    C.bobPublicMachine.outSeq ω = C.publicMachine.outSeq ω := by
  have hrun : ∀ n, C.bobPublicMachine.run (ω.take n) = C.publicMachine.run (ω.take n) :=
    fun n => C.bob_reads_public ω hω.1 n
  funext k
  unfold MonoMachine.outSeq
  simp_rw [hrun]

theorem survivesPublic_inter_preimage_cyl (x : List Bool) :
    C.SurvivesPublic ∩ C.publicMachine.outSeq ⁻¹' cyl x =
      C.SurvivesPublic ∩ Produces C.publicMachine x := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, cyl, Set.mem_ofPred_eq]
  refine and_congr_right fun hω => ?_
  obtain ⟨m, hm⟩ := hω.2 x.length
  exact ⟨mem_produces_of_take_outSeq hm, take_outSeq_of_mem_produces⟩

theorem publicLaw_absolutelyContinuous {U : MonoMachine Bool} (hU : Universal U)
    (hSurv : tapeMeasure C.SurvivesPublic ≠ 0) :
    C.publicLaw ≪ algPriorMeasure U := by
  have := C.isProbabilityMeasure_publicLaw hSurv
  obtain ⟨w, hw⟩ := hU C.publicMachine
  have hsmul : (2⁻¹ ^ w.length * tapeMeasure C.SurvivesPublic) • C.publicLaw ≤
      algPriorMeasure U := by
    refine smul_le_of_cyl_le (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) fun x => ?_
    rw [hU.algPriorMeasure_cyl, publicLaw,
      Measure.map_apply (measurable_outSeq C.publicMachine) (measurableSet_cyl x),
      cond_apply C.measurableSet_survivesPublic, C.survivesPublic_inter_preimage_cyl,
      mul_assoc, ← mul_assoc (tapeMeasure C.SurvivesPublic),
      ENNReal.mul_inv_cancel hSurv (measure_ne_top _ _), one_mul]
    exact (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) zero_le).trans
      ((hw.dominates x).trans (M_le_algPrior U x))
  have hc : (2⁻¹ : ℝ≥0∞) ^ w.length * tapeMeasure C.SurvivesPublic ≠ 0 :=
    mul_ne_zero (by simp) hSurv
  exact (Measure.absolutelyContinuous_smul hc).trans (Measure.absolutelyContinuous_of_le hsmul)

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
  obtain ⟨wA, hwA⟩ := hUA C.publicMachine
  have hSpos : 0 < tapeMeasure.real C.SurvivesPublic :=
    ENNReal.toReal_pos hSurv (measure_ne_top _ _)
  have hc : 0 < (2⁻¹ : ℝ) ^ wA.length * tapeMeasure.real C.SurvivesPublic :=
    mul_pos (by positivity) hSpos
  have hdomA : ∀ x, ((2⁻¹ : ℝ) ^ wA.length * tapeMeasure.real C.SurvivesPublic) *
      prefixMass C.publicLaw x ≤ (algPrior U_A x).toReal := by
    intro x
    have hcyl : 2⁻¹ ^ wA.length * tapeMeasure C.SurvivesPublic * C.publicLaw (cyl x) ≤
        algPrior U_A x := by
      rw [publicLaw, Measure.map_apply (measurable_outSeq C.publicMachine) (measurableSet_cyl x),
        cond_apply C.measurableSet_survivesPublic, C.survivesPublic_inter_preimage_cyl,
        mul_assoc, ← mul_assoc (tapeMeasure C.SurvivesPublic),
        ENNReal.mul_inv_cancel hSurv (measure_ne_top _ _), one_mul]
      exact (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) zero_le).trans
        ((hwA.dominates x).trans (M_le_algPrior U_A x))
    have hr := ENNReal.toReal_mono (algPrior_le_one U_A x |>.trans_lt ENNReal.one_lt_top).ne hcyl
    simpa [prefixMass_eq, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv] using hr
  have hmA := ae_mergesAlong (isBitSemimeasure_algPrior U_A) hc hdomA
  have hacA := C.publicLaw_absolutelyContinuous hUA hSurv
  have hacB := C.publicLaw_absolutelyContinuous hUB hSurv
  have htvA := ae_tendsto_condVariation hacA
  have htvB := ae_tendsto_condVariation hacB
  have hag := ae_shared_reports_no_i_o_disagreement hacA hacB
  have hall : ∀ᵐ z ∂C.publicLaw,
      MergesAlong (fun x => (algPrior U_A x).toReal) (prefixMass C.publicLaw) z ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_A) (z.take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_B) (z.take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation (algPriorMeasure U_A) (algPriorMeasure U_B) (z.take n))
        atTop (𝓝 0) := by
    filter_upwards [hmA, htvA, htvB, hag] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1⟩
  have hpull : ∀ᵐ ω ∂(tapeMeasure[|C.SurvivesPublic]),
      MergesAlong (fun x => (algPrior U_A x).toReal) (prefixMass C.publicLaw)
        (C.publicMachine.outSeq ω) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_A)
        ((C.publicMachine.outSeq ω).take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_B)
        ((C.publicMachine.outSeq ω).take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation (algPriorMeasure U_A) (algPriorMeasure U_B)
        ((C.publicMachine.outSeq ω).take n)) atTop (𝓝 0) :=
    ae_of_ae_map (measurable_outSeq C.publicMachine).aemeasurable hall
  rw [ae_iff, cond_apply C.measurableSet_survivesPublic, mul_eq_zero] at hpull
  have hinter := hpull.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have hae : ∀ᵐ ω ∂tapeMeasure, ω ∈ C.SurvivesPublic →
      MergesAlong (fun x => (algPrior U_A x).toReal) (prefixMass C.publicLaw)
        (C.publicMachine.outSeq ω) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_A)
        ((C.publicMachine.outSeq ω).take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation C.publicLaw (algPriorMeasure U_B)
        ((C.publicMachine.outSeq ω).take n)) atTop (𝓝 0) ∧
      Tendsto (fun n => condVariation (algPriorMeasure U_A) (algPriorMeasure U_B)
        ((C.publicMachine.outSeq ω).take n)) atTop (𝓝 0) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hinter
    simp only [Set.mem_ofPred_eq, not_imp] at hω
    exact hω
  filter_upwards [hae] with ω hω hmem
  rw [C.outSeq_alice_eq_public hmem, C.outSeq_bob_eq_public hmem]
  exact hω hmem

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
      | zero => simp [OntologicalWorld.bobMachine, meteoriteWorld, Tape.take] at hk
      | succ k' =>
        rw [Tape.take, List.ofFn_succ] at hk
        cases h0 : ω 0
        · cases k' with
          | zero => simp [OntologicalWorld.bobMachine, meteoriteWorld, h0] at hk
          | succ k'' =>
            simp [OntologicalWorld.bobMachine, meteoriteWorld, List.ofFn_succ, h0] at hk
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
    simp only [OntologicalWorld.PublicChannel.SurvivesPublic, meteoritePublicChannel,
      OntologicalWorld.PublicChannel.publicMachine, OntologicalWorld.SurvivesB,
      OntologicalWorld.bobMachine, Set.mem_inter_iff, and_iff_left_iff_imp]
    intro hωB
    refine ⟨fun m => ⟨m + 1, ?_⟩, hωB⟩
    rw [Tape.take, List.ofFn_succ]
    simp [OntologicalWorld.aliceMachine, meteoriteWorld]
  rw [heq, hB]

/-! ### Dynamic Private-Information Bayesian Agreement via Bounded-Precision Reports -/

section BoundedPrecisionBayesianAgreement

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Pythagorean Identity for Conditional Expectation (`pythagoras_condExp_bounded`)**:
For any sub-σ-algebra `m ≤ mX`, bounded random variable `Y` (`|Y| ≤ 1` a.e.), and `m`-strongly
measurable bounded `Z` (`|Z| ≤ 2` a.e.), `Y - μ[Y | m]` is orthogonal in `L²(μ)` to `μ[Y | m] - Z`:
`∫ (Y - Z)² dμ = ∫ (Y - μ[Y | m])² dμ + ∫ (μ[Y | m] - Z)² dμ`. -/
theorem pythagoras_condExp_bounded {m : MeasurableSpace X} (hm : m ≤ mX)
    {Y Z : X → ℝ} (hY_meas : AEStronglyMeasurable Y μ) (hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ 1)
    (hZ_meas : StronglyMeasurable[m] Z) (hZ_bdd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 2) :
    ∫ ω, (Y ω - Z ω) ^ 2 ∂μ =
      ∫ ω, (Y ω - μ[Y | m] ω) ^ 2 ∂μ + ∫ ω, (μ[Y | m] ω - Z ω) ^ 2 ∂μ := by
  set p := μ[Y | m]
  have hp_meas : StronglyMeasurable[m] p := stronglyMeasurable_condExp
  have hp_ae : AEStronglyMeasurable p μ := (hp_meas.mono hm).aestronglyMeasurable
  have hp_bdd : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
  have hY_int : Integrable Y μ := Integrable.of_bound hY_meas 1 hY_bdd
  have hp_int : Integrable p μ := integrable_condExp
  have hdiff_meas : StronglyMeasurable[m] (p - Z) := hp_meas.sub hZ_meas
  have hdiff_bdd : ∀ᵐ ω ∂μ, ‖(p - Z) ω‖ ≤ 3 := by
    filter_upwards [hp_bdd, hZ_bdd] with ω h1 h2
    calc ‖p ω - Z ω‖ ≤ ‖p ω‖ + ‖Z ω‖ := norm_sub_le _ _
      _ ≤ 1 + 2 := add_le_add h1 h2
      _ = 3 := by norm_num
  have h1_int : Integrable (fun ω => (Y ω - p ω) ^ 2) μ := by
    refine Integrable.of_bound ((hY_meas.sub hp_ae).pow 2) 4 ?_
    filter_upwards [hY_bdd, hp_bdd] with ω hy hp'
    have habs : |Y ω - p ω| ≤ 2 := by
      calc |Y ω - p ω| = ‖Y ω - p ω‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Y ω‖ + ‖p ω‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hy hp'
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_pow, sq_le_sq]
    simpa using habs
  have h2_int : Integrable (fun ω => (p ω - Z ω) ^ 2) μ := by
    refine Integrable.of_bound (((hdiff_meas.mono hm).aestronglyMeasurable).pow 2) 9 ?_
    filter_upwards [hdiff_bdd] with ω hd
    rw [Real.norm_eq_abs, abs_pow]
    have hd' : |p ω - Z ω| ≤ 3 := by rwa [← Real.norm_eq_abs]
    nlinarith [abs_nonneg (p ω - Z ω)]
  have hcross_int : Integrable (fun ω => 2 * ((p ω - Z ω) * (Y ω - p ω))) μ := by
    refine Integrable.of_bound
      (aestronglyMeasurable_const.mul
        (((hdiff_meas.mono hm).aestronglyMeasurable).mul (hY_meas.sub hp_ae))) 12 ?_
    filter_upwards [hdiff_bdd, hY_bdd, hp_bdd] with ω hd hy hp'
    have hYp : ‖Y ω - p ω‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul, Real.norm_ofNat]
    nlinarith [norm_nonneg (p ω - Z ω), norm_nonneg (Y ω - p ω)]
  have horth : ∫ ω, (p ω - Z ω) * (Y ω - p ω) ∂μ = 0 := by
    have hpull : μ[(p - Z) * (Y - p) | m] =ᵐ[μ] (p - Z) * μ[Y - p | m] :=
      condExp_stronglyMeasurable_mul_of_bound hm hdiff_meas (hY_int.sub hp_int) 3 hdiff_bdd
    have hsub : μ[Y - p | m] =ᵐ[μ] p - μ[p | m] := condExp_sub hY_int hp_int m
    have hidem : μ[p | m] = p := condExp_of_stronglyMeasurable hm hp_meas hp_int
    have hzero : μ[(p - Z) * (Y - p) | m] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hsub] with ω hp1 hp2
      simp only [Pi.mul_apply, Pi.sub_apply, hidem, sub_self, mul_zero, Pi.zero_apply] at hp1 hp2 ⊢
      rw [hp1, hp2, sub_self, mul_zero]
    have hint_ce := integral_condExp hm (f := (p - Z) * (Y - p)) (μ := μ)
    rw [integral_congr_ae hzero, integral_zero] at hint_ce
    exact hint_ce.symm
  have hexpand : (fun ω => (Y ω - Z ω) ^ 2) =
      fun ω => ((Y ω - p ω) ^ 2 + (p ω - Z ω) ^ 2) + 2 * ((p ω - Z ω) * (Y ω - p ω)) := by
    funext ω; ring
  rw [hexpand, integral_add (h1_int.add h2_int) hcross_int, integral_add h1_int h2_int,
    integral_const_mul, horth, mul_zero, add_zero]

/-- **Quantitative Bounded-Precision Bayesian Agreement (`l2_disagreement_le_of_bounded_precision_reports`)**:
Let `ℱ_A, ℱ_B : Filtration ℕ mX` be two Bayesian observers' growing information filtrations on a
probability space `(X, mX, μ)`, and let `E : Set X` be a measurable event (`Y = E.indicator 1`).
Suppose at each round `n`, Alice broadcasts a bounded-precision posterior report `q_A n` (`ℱ_A n`-measurable,
heard by Bob at `ℱ_B (n + 1)`) and Bob broadcasts `q_B n` (`ℱ_B n`-measurable, heard by Alice at
`ℱ_A (n + 1)`), with quantization error `|q_A n - μ[Y | ℱ_A n]| ≤ δ` and `|q_B n - μ[Y | ℱ_B n]| ≤ δ`
(`0 ≤ δ ≤ 1`). Then their asymptotic posteriors `p_A_∞ = μ[Y | ⨆ n, ℱ_A n]` and
`p_B_∞ = μ[Y | ⨆ n, ℱ_B n]` satisfy:
`∫ ω, (p_A_∞ ω - p_B_∞ ω) ^ 2 ∂μ ≤ 9 * δ ^ 2`. -/
theorem l2_disagreement_le_of_bounded_precision_reports
    (ℱ_A ℱ_B : Filtration ℕ mX) {E : Set X} (hE : MeasurableSet E)
    (q_A q_B : ℕ → X → ℝ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hqA_self : ∀ n, StronglyMeasurable[ℱ_A n] (q_A n))
    (hqA_hear : ∀ n, StronglyMeasurable[ℱ_B (n + 1)] (q_A n))
    (hqB_self : ∀ n, StronglyMeasurable[ℱ_B n] (q_B n))
    (hqB_hear : ∀ n, StronglyMeasurable[ℱ_A (n + 1)] (q_B n))
    (hqA_err : ∀ n, ∀ᵐ ω ∂μ, |q_A n ω - μ[E.indicator (1 : X → ℝ) | ℱ_A n] ω| ≤ δ)
    (hqB_err : ∀ n, ∀ᵐ ω ∂μ, |q_B n ω - μ[E.indicator (1 : X → ℝ) | ℱ_B n] ω| ≤ δ) :
    ∫ ω, (μ[E.indicator (1 : X → ℝ) | ⨆ n, ℱ_A n] ω -
        μ[E.indicator (1 : X → ℝ) | ⨆ n, ℱ_B n] ω) ^ 2 ∂μ ≤
      9 * δ ^ 2 := by
  set Y : X → ℝ := E.indicator (1 : X → ℝ)
  set mA : MeasurableSpace X := ⨆ n, ℱ_A n
  set mB : MeasurableSpace X := ⨆ n, ℱ_B n
  have hmA : mA ≤ mX := iSup_le fun n => ℱ_A.le n
  have hmB : mB ≤ mX := iSup_le fun n => ℱ_B.le n
  set pA_inf := μ[Y | mA]
  set pB_inf := μ[Y | mB]
  have hY_meas : AEStronglyMeasurable Y μ :=
    ((stronglyMeasurable_const (c := (1 : ℝ))).indicator hE).aestronglyMeasurable
  have hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ 1 := ae_of_all _ fun ω => by
    by_cases h : ω ∈ E <;> simp [Y, h]
  have hpA_inf_meas : StronglyMeasurable[mA] pA_inf := stronglyMeasurable_condExp
  have hpB_inf_meas : StronglyMeasurable[mB] pB_inf := stronglyMeasurable_condExp
  have hpA_inf_bdd : ∀ᵐ ω ∂μ, ‖pA_inf ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
  have hpB_inf_bdd : ∀ᵐ ω ∂μ, ‖pB_inf ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hY_bdd
  -- Martingale L² error `e_n := ∫ (pA_inf - pA n)² + ∫ (pB_inf - pB n)² → 0` by Dominated Convergence:
  let e : ℕ → ℝ := fun n =>
    ∫ ω, (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2 ∂μ + ∫ ω, (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2 ∂μ
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    have htA : Tendsto (fun n => ∫ ω, (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hconv : ∀ᵐ ω ∂μ,
          Tendsto (fun n => (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2) atTop (𝓝 0) := by
        filter_upwards [tendsto_ae_condExp (ℱ := ℱ_A) Y] with ω hω
        have := (tendsto_const_nhds.sub hω).pow 2
        simpa [pA_inf, mA] using this
      have hmeas_n : ∀ n, AEStronglyMeasurable (fun ω => (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2) μ :=
        fun n => (((hpA_inf_meas.mono hmA).sub
          (stronglyMeasurable_condExp.mono (ℱ_A.le n))).pow 2).aestronglyMeasurable
      have hbound_n : ∀ n, ∀ᵐ ω ∂μ, ‖(pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2‖ ≤ 4 := fun n => by
        filter_upwards [hpA_inf_bdd, ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_A n) hY_bdd]
          with ω h1 h2
        have hd : |pA_inf ω - μ[Y | ℱ_A n] ω| ≤ 2 := by
          rw [← Real.norm_eq_abs]
          exact (norm_sub_le _ _).trans (by linarith)
        rw [Real.norm_eq_abs, abs_pow]
        nlinarith [abs_nonneg (pA_inf ω - μ[Y | ℱ_A n] ω)]
      simpa using tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ)) hmeas_n
        (integrable_const 4) hbound_n hconv
    have htB : Tendsto (fun n => ∫ ω, (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hconv : ∀ᵐ ω ∂μ,
          Tendsto (fun n => (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2) atTop (𝓝 0) := by
        filter_upwards [tendsto_ae_condExp (ℱ := ℱ_B) Y] with ω hω
        have := (tendsto_const_nhds.sub hω).pow 2
        simpa [pB_inf, mB] using this
      have hmeas_n : ∀ n, AEStronglyMeasurable (fun ω => (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2) μ :=
        fun n => (((hpB_inf_meas.mono hmB).sub
          (stronglyMeasurable_condExp.mono (ℱ_B.le n))).pow 2).aestronglyMeasurable
      have hbound_n : ∀ n, ∀ᵐ ω ∂μ, ‖(pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2‖ ≤ 4 := fun n => by
        filter_upwards [hpB_inf_bdd, ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_B n) hY_bdd]
          with ω h1 h2
        have hd : |pB_inf ω - μ[Y | ℱ_B n] ω| ≤ 2 := by
          rw [← Real.norm_eq_abs]
          exact (norm_sub_le _ _).trans (by linarith)
        rw [Real.norm_eq_abs, abs_pow]
        nlinarith [abs_nonneg (pB_inf ω - μ[Y | ℱ_B n] ω)]
      simpa using tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ)) hmeas_n
        (integrable_const 4) hbound_n hconv
    simpa using htA.add htB
  -- Show for every `n` that `∫ (pA_inf - pB_inf)² ≤ 6 * e n + 9 * δ ^ 2`:
  have hstep : ∀ n : ℕ, ∫ ω, (pA_inf ω - pB_inf ω) ^ 2 ∂μ ≤ 6 * e n + 9 * δ ^ 2 := by
    intro n
    have hqA_bdd : ∀ᵐ ω ∂μ, ‖q_A n ω‖ ≤ 2 := by
      filter_upwards [hqA_err n, ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_A n) hY_bdd]
        with ω herr hp
      have h1 : ‖q_A n ω - μ[Y | ℱ_A n] ω‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact herr.trans hδ1
      calc ‖q_A n ω‖ = ‖(q_A n ω - μ[Y | ℱ_A n] ω) + μ[Y | ℱ_A n] ω‖ := by ring_nf
        _ ≤ ‖q_A n ω - μ[Y | ℱ_A n] ω‖ + ‖μ[Y | ℱ_A n] ω‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 hp
        _ = 2 := by norm_num
    have hqB_bdd : ∀ᵐ ω ∂μ, ‖q_B n ω‖ ≤ 2 := by
      filter_upwards [hqB_err n, ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_B n) hY_bdd]
        with ω herr hp
      have h1 : ‖q_B n ω - μ[Y | ℱ_B n] ω‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact herr.trans hδ1
      calc ‖q_B n ω‖ = ‖(q_B n ω - μ[Y | ℱ_B n] ω) + μ[Y | ℱ_B n] ω‖ := by ring_nf
        _ ≤ ‖q_B n ω - μ[Y | ℱ_B n] ω‖ + ‖μ[Y | ℱ_B n] ω‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 hp
        _ = 2 := by norm_num
    have hpAn_bdd : ∀ᵐ ω ∂μ, ‖μ[Y | ℱ_A n] ω‖ ≤ 2 := by
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_A n) hY_bdd] with ω h
      linarith
    have hpBn_bdd : ∀ᵐ ω ∂μ, ‖μ[Y | ℱ_B n] ω‖ ≤ 2 := by
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_B n) hY_bdd] with ω h
      linarith
    -- Four Pythagorean decompositions:
    have hPyth1 := pythagoras_condExp_bounded hmB hY_meas hY_bdd
      ((hqA_hear n).mono (le_iSup ℱ_B (n + 1))) hqA_bdd
    have hPyth2 := pythagoras_condExp_bounded (ℱ_A.le n) hY_meas hY_bdd (hqA_self n) hqA_bdd
    have hPyth3 := pythagoras_condExp_bounded hmA hY_meas hY_bdd
      (stronglyMeasurable_condExp.mono (le_iSup ℱ_A n)) hpAn_bdd
    have hPyth4 := pythagoras_condExp_bounded hmA hY_meas hY_bdd
      ((hqB_hear n).mono (le_iSup ℱ_A (n + 1))) hqB_bdd
    have hPyth5 := pythagoras_condExp_bounded (ℱ_B.le n) hY_meas hY_bdd (hqB_self n) hqB_bdd
    have hPyth6 := pythagoras_condExp_bounded hmB hY_meas hY_bdd
      (stronglyMeasurable_condExp.mono (le_iSup ℱ_B n)) hpBn_bdd
    have herrA_sq : ∫ ω, (μ[Y | ℱ_A n] ω - q_A n ω) ^ 2 ∂μ ≤ δ ^ 2 := by
      calc ∫ ω, (μ[Y | ℱ_A n] ω - q_A n ω) ^ 2 ∂μ
          ≤ ∫ _ : X, δ ^ 2 ∂μ := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine Integrable.of_bound
                (((stronglyMeasurable_condExp.sub (hqA_self n)).mono (ℱ_A.le n)).pow 2).aestronglyMeasurable
                1 ?_
              filter_upwards [hqA_err n] with ω herr
              rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
              nlinarith [abs_nonneg (q_A n ω - μ[Y | ℱ_A n] ω)]
            · filter_upwards [hqA_err n] with ω herr
              rw [← abs_sub_comm (q_A n ω)] at *
              nlinarith [abs_nonneg (q_A n ω - μ[Y | ℱ_A n] ω)]
        _ = δ ^ 2 := by simp
    have herrB_sq : ∫ ω, (μ[Y | ℱ_B n] ω - q_B n ω) ^ 2 ∂μ ≤ δ ^ 2 := by
      calc ∫ ω, (μ[Y | ℱ_B n] ω - q_B n ω) ^ 2 ∂μ
          ≤ ∫ _ : X, δ ^ 2 ∂μ := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine Integrable.of_bound
                (((stronglyMeasurable_condExp.sub (hqB_self n)).mono (ℱ_B.le n)).pow 2).aestronglyMeasurable
                1 ?_
              filter_upwards [hqB_err n] with ω herr
              rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
              nlinarith [abs_nonneg (q_B n ω - μ[Y | ℱ_B n] ω)]
            · filter_upwards [hqB_err n] with ω herr
              nlinarith [abs_nonneg (q_B n ω - μ[Y | ℱ_B n] ω),
                show |μ[Y | ℱ_B n] ω - q_B n ω| = |q_B n ω - μ[Y | ℱ_B n] ω| from abs_sub_comm _ _]
        _ = δ ^ 2 := by simp
    have hnonneg_B : 0 ≤ ∫ ω, (pA_inf ω - q_B n ω) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hnonneg_eB : 0 ≤ ∫ ω, (pB_inf ω - μ[Y | ℱ_B n] ω) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hB_qA : ∫ ω, (pB_inf ω - q_A n ω) ^ 2 ∂μ ≤ e n + 2 * δ ^ 2 := by
      dsimp only [e]
      linarith
    -- Pointwise `(pA_inf - pB_inf)² ≤ 3 * ((pB_inf - q_A n)² + (q_A n - pA n)² + (pA_inf - pA n)²)`:
    have hint_AB : Integrable (fun ω => (pA_inf ω - pB_inf ω) ^ 2) μ := by
      refine Integrable.of_bound
        (((hpA_inf_meas.mono hmA).sub (hpB_inf_meas.mono hmB)).pow 2).aestronglyMeasurable 4 ?_
      filter_upwards [hpA_inf_bdd, hpB_inf_bdd] with ω h1 h2
      have hd : |pA_inf ω - pB_inf ω| ≤ 2 := by
        rw [← Real.norm_eq_abs]; exact (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (pA_inf ω - pB_inf ω)]
    have hint_t1 : Integrable (fun ω => (pB_inf ω - q_A n ω) ^ 2) μ := by
      refine Integrable.of_bound
        (((hpB_inf_meas.mono hmB).sub ((hqA_self n).mono (ℱ_A.le n))).pow 2).aestronglyMeasurable
        9 ?_
      filter_upwards [hpB_inf_bdd, hqA_bdd] with ω h1 h2
      have hd : |pB_inf ω - q_A n ω| ≤ 3 := by
        rw [← Real.norm_eq_abs]; exact (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (pB_inf ω - q_A n ω)]
    have hint_t2 : Integrable (fun ω => (μ[Y | ℱ_A n] ω - q_A n ω) ^ 2) μ := by
      refine Integrable.of_bound
        (((stronglyMeasurable_condExp.sub (hqA_self n)).mono (ℱ_A.le n)).pow 2).aestronglyMeasurable
        1 ?_
      filter_upwards [hqA_err n] with ω herr
      rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
      nlinarith [abs_nonneg (q_A n ω - μ[Y | ℱ_A n] ω)]
    have hint_t3 : Integrable (fun ω => (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2) μ := by
      refine Integrable.of_bound
        (((hpA_inf_meas.mono hmA).sub
          (stronglyMeasurable_condExp.mono (ℱ_A.le n))).pow 2).aestronglyMeasurable 4 ?_
      filter_upwards [hpA_inf_bdd, ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ_A n) hY_bdd]
        with ω h1 h2
      have hd : |pA_inf ω - μ[Y | ℱ_A n] ω| ≤ 2 := by
        rw [← Real.norm_eq_abs]; exact (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (pA_inf ω - μ[Y | ℱ_A n] ω)]
    have htri : ∫ ω, (pA_inf ω - pB_inf ω) ^ 2 ∂μ ≤
        3 * (∫ ω, (pB_inf ω - q_A n ω) ^ 2 ∂μ +
          ∫ ω, (μ[Y | ℱ_A n] ω - q_A n ω) ^ 2 ∂μ +
          ∫ ω, (pA_inf ω - μ[Y | ℱ_A n] ω) ^ 2 ∂μ) := by
      rw [← integral_add (hint_t1.add hint_t2) hint_t3, ← integral_add hint_t1 hint_t2,
        ← integral_const_mul]
      refine integral_mono hint_AB (((hint_t1.add hint_t2).add hint_t3).const_mul 3) fun ω => ?_
      nlinarith [sq_nonneg ((pB_inf ω - q_A n ω) + (μ[Y | ℱ_A n] ω - pA_inf ω)),
        sq_nonneg ((pB_inf ω - q_A n ω) - (q_A n ω - μ[Y | ℱ_A n] ω)),
        sq_nonneg ((q_A n ω - μ[Y | ℱ_A n] ω) + (μ[Y | ℱ_A n] ω - pA_inf ω))]
    dsimp only [e] at hB_qA ⊢
    linarith
  have hlim_rhs : Tendsto (fun n => 6 * e n + 9 * δ ^ 2) atTop (𝓝 (9 * δ ^ 2)) := by
    simpa using (he_tendsto.const_mul 6).add_const (9 * δ ^ 2)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hstep)

/-- **Asymptotic Agreement Under Refining Bounded-Precision Posterior Reports
(`ae_no_i_o_disagreement_of_refining_reports`)**:
If at round `n` Alice and Bob exchange finite-bit posterior reports of precision `δ n → 0`
(for example, `(n + 1)`-bit dyadic truncations `⌊2^{n+1} p⌋ / 2^{n+1}` with `δ n = 2^{-(n+1)}`),
then for `μ`-almost every `ω`, `|μ[E.indicator 1 | ℱ_A n] ω - μ[E.indicator 1 | ℱ_B n] ω| → 0`,
and for every `ε > 0`, they **cannot disagree by `≥ ε` infinitely often**. -/
theorem ae_no_i_o_disagreement_of_refining_reports
    (ℱ_A ℱ_B : Filtration ℕ mX) {E : Set X} (hE : MeasurableSet E)
    (q_A q_B : ℕ → X → ℝ) (δ : ℕ → ℝ)
    (hδ1 : ∀ n, δ n ≤ 1) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hqA_self : ∀ n, StronglyMeasurable[ℱ_A n] (q_A n))
    (hqA_hear : ∀ n, StronglyMeasurable[ℱ_B (n + 1)] (q_A n))
    (hqB_self : ∀ n, StronglyMeasurable[ℱ_B n] (q_B n))
    (hqB_hear : ∀ n, StronglyMeasurable[ℱ_A (n + 1)] (q_B n))
    (hqA_err : ∀ n, ∀ᵐ ω ∂μ, |q_A n ω - μ[E.indicator (1 : X → ℝ) | ℱ_A n] ω| ≤ δ n)
    (hqB_err : ∀ n, ∀ᵐ ω ∂μ, |q_B n ω - μ[E.indicator (1 : X → ℝ) | ℱ_B n] ω| ≤ δ n) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n =>
        |μ[E.indicator (1 : X → ℝ) | ℱ_A n] ω - μ[E.indicator (1 : X → ℝ) | ℱ_B n] ω|)
        atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ¬ ∃ᶠ n in atTop,
          ε ≤ |μ[E.indicator (1 : X → ℝ) | ℱ_A n] ω - μ[E.indicator (1 : X → ℝ) | ℱ_B n] ω| := by
  set Y : X → ℝ := E.indicator (1 : X → ℝ)
  set mA : MeasurableSpace X := ⨆ n, ℱ_A n
  set mB : MeasurableSpace X := ⨆ n, ℱ_B n
  have hmA : mA ≤ mX := iSup_le fun n => ℱ_A.le n
  have hmB : mB ≤ mX := iSup_le fun n => ℱ_B.le n
  set pA_inf := μ[Y | mA]
  set pB_inf := μ[Y | mB]
  -- Apply `l2_disagreement_le_of_bounded_precision_reports` to the shifted filtrations `n ↦ ℱ (N + n)`
  -- for every `ε' > 0` where `δ (N + n) ≤ ε'`!
  have hint_sq : Integrable (fun ω => (pA_inf ω - pB_inf ω) ^ 2) μ := by
    have hY_bdd : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ 1 := ae_of_all _ fun ω => by
      by_cases h : ω ∈ E <;> simp [Y, h]
    refine Integrable.of_bound
      ((((stronglyMeasurable_condExp (m := mA)).mono hmA).sub
        ((stronglyMeasurable_condExp (m := mB)).mono hmB)).pow 2).aestronglyMeasurable 4 ?_
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := mA) hY_bdd,
      ae_bdd_norm_condExp_of_ae_bdd_norm (m := mB) hY_bdd] with ω h1 h2
    have hd : |pA_inf ω - pB_inf ω| ≤ 2 := by
      rw [← Real.norm_eq_abs]; exact (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg (pA_inf ω - pB_inf ω)]
  have hL2_zero : ∫ ω, (pA_inf ω - pB_inf ω) ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    refine le_of_forall_pos_lt_add fun η hη => ?_
    rw [zero_add]
    set r := min 1 (Real.sqrt (η / 10))
    have hr_pos : 0 < r := lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity))
    have hr1 : r ≤ 1 := min_le_left _ _
    obtain ⟨N, hN⟩ := (hδ_lim.eventually (gt_mem_nhds hr_pos)).exists_forall_of_atTop
    let shiftA : Filtration ℕ mX :=
      { seq := fun k => ℱ_A (N + k)
        mono' := fun i j hij => ℱ_A.mono (Nat.add_le_add_left hij N)
        le' := fun k => ℱ_A.le (N + k) }
    let shiftB : Filtration ℕ mX :=
      { seq := fun k => ℱ_B (N + k)
        mono' := fun i j hij => ℱ_B.mono (Nat.add_le_add_left hij N)
        le' := fun k => ℱ_B.le (N + k) }
    have hiSupA' : (⨆ k, shiftA k) = mA :=
      le_antisymm (iSup_le fun k => le_iSup ℱ_A (N + k))
        (iSup_le fun n => (ℱ_A.mono (Nat.le_add_left n N)).trans (le_iSup shiftA n))
    have hiSupB' : (⨆ k, shiftB k) = mB :=
      le_antisymm (iSup_le fun k => le_iSup ℱ_B (N + k))
        (iSup_le fun n => (ℱ_B.mono (Nat.le_add_left n N)).trans (le_iSup shiftB n))
    have hle := l2_disagreement_le_of_bounded_precision_reports (μ := μ) shiftA shiftB hE
      (fun k => q_A (N + k)) (fun k => q_B (N + k)) hr1
      (fun k => hqA_self (N + k))
      (fun k => by simpa [shiftB, Nat.add_assoc] using hqA_hear (N + k))
      (fun k => hqB_self (N + k))
      (fun k => by simpa [shiftA, Nat.add_assoc] using hqB_hear (N + k))
      (fun k => (hqA_err (N + k)).mono fun ω h => h.trans (hN (N + k) (Nat.le_add_right N k)).le)
      (fun k => (hqB_err (N + k)).mono fun ω h => h.trans (hN (N + k) (Nat.le_add_right N k)).le)
    rw [hiSupA', hiSupB'] at hle
    have hr_sq : r ^ 2 ≤ η / 10 := by
      calc r ^ 2 ≤ Real.sqrt (η / 10) ^ 2 :=
            pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2
        _ = η / 10 := Real.sq_sqrt (by positivity)
    linarith
  have hae_eq : (fun ω => (pA_inf ω - pB_inf ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).1 hL2_zero
  filter_upwards [tendsto_ae_condExp (ℱ := ℱ_A) Y, tendsto_ae_condExp (ℱ := ℱ_B) Y, hae_eq]
    with ω hA hB hsq
  have heq_inf : pA_inf ω = pB_inf ω := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  have hlim : Tendsto (fun n => |μ[Y | ℱ_A n] ω - μ[Y | ℱ_B n] ω|) atTop (𝓝 0) := by
    have := (hA.sub hB).abs
    simpa [pA_inf, pB_inf, mA, mB, heq_inf] using this
  refine ⟨hlim, fun {ε} hε hfreq => ?_⟩
  have hev := hlim.eventually (gt_mem_nhds hε)
  exact (hfreq.and_eventually hev).exists.elim fun _ ⟨hge, hlt⟩ => not_lt_of_ge hge hlt

end BoundedPrecisionBayesianAgreement

/-- **Negative Test (`private_filtrations_disagree_without_reports`)**: without public report
exchange, two Bayesian observers sharing the exact same prior `tapeMeasure` can permanently disagree
by `1 / 2` at *every* round `n` along `tapeMeasure`-almost every trajectory. -/
theorem private_filtrations_disagree_without_reports :
    ∃ (ℱ_A ℱ_B : Filtration ℕ (inferInstance : MeasurableSpace Tape)) (E : Set Tape),
      MeasurableSet E ∧
      ∀ ω : Tape, ∀ n : ℕ,
        |tapeMeasure[E.indicator (1 : Tape → ℝ) | ℱ_A n] ω -
            tapeMeasure[E.indicator (1 : Tape → ℝ) | ℱ_B n] ω| = 1 / 2 := by
  let ℱ_A : Filtration ℕ (inferInstance : MeasurableSpace Tape) :=
    { seq := fun _ => prefixFiltration 1
      mono' := fun _ _ _ => le_rfl
      le' := fun _ => prefixFiltration.le 1 }
  let ℱ_B : Filtration ℕ (inferInstance : MeasurableSpace Tape) :=
    { seq := fun _ => ⊥
      mono' := fun _ _ _ => le_rfl
      le' := fun _ => bot_le }
  let E : Set Tape := cyl [true]
  have hEm : MeasurableSet E := measurableSet_cyl [true]
  have hE_f1 : MeasurableSet[prefixFiltration 1] E :=
    measurableSet_prefixFiltration_iff.2 ⟨{[true]}, rfl⟩
  have hY_sm : StronglyMeasurable[prefixFiltration 1] (E.indicator (1 : Tape → ℝ)) :=
    (stronglyMeasurable_const (c := (1 : ℝ))).indicator hE_f1
  have hY_int : Integrable (E.indicator (1 : Tape → ℝ)) tapeMeasure :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hE_prob : tapeMeasure.real E = 1 / 2 := by
    rw [measureReal_def, show E = {ω : Tape | ω.take 1 = [true]} from rfl,
      tapeMeasure_take_eq (by simp)]
    norm_num
  refine ⟨ℱ_A, ℱ_B, E, hEm, fun ω n => ?_⟩
  have hA : tapeMeasure[E.indicator (1 : Tape → ℝ) | ℱ_A n] = E.indicator (1 : Tape → ℝ) :=
    condExp_of_stronglyMeasurable (prefixFiltration.le 1) hY_sm hY_int
  have hB : tapeMeasure[E.indicator (1 : Tape → ℝ) | ℱ_B n] = fun _ => (1 / 2 : ℝ) := by
    rw [show ℱ_B n = ⊥ from rfl, condExp_bot, integral_indicator_one hEm, hE_prob]
  rw [congrFun hA ω, congrFun hB ω]
  by_cases hω : ω ∈ E <;> simp [hω] <;> norm_num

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
#print axioms SOA.Embedded.l2_disagreement_le_of_bounded_precision_reports
#print axioms SOA.Embedded.ae_no_i_o_disagreement_of_refining_reports
#print axioms SOA.Embedded.private_filtrations_disagree_without_reports
