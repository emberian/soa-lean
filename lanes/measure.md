# Lane A (measure) notes

File: SOA/Solomonoff/Measure.lean (imports only SOA.Solomonoff.Basic). Status: GREEN, no sorry,
module built (`lake build SOA.Solomonoff.Measure`). Axioms of every headline theorem:
[propext, Classical.choice, Quot.sound] (log: lanes/measure-logs/axioms.log).
Only warnings: `PMF.bernoulli_apply` deprecated, forced by the frozen `coin := PMF.bernoulli ...`.

## API for other lanes (namespace SOA.Solomonoff)
- `Tape.shift k ω := fun i => ω (i + k)`
- `Tape.length_take`, `Tape.getElem_take`, `Tape.take_eq_iff`, `Tape.take_prefix_take (n ≤ m)`,
  `Tape.prefix_take_iff (q.length ≤ n) : q <+: ω.take n ↔ ω.take q.length = q`,
  `Tape.take_eq_take_prefix` (two words read off one tape are comparable)
- `Tape.take_prepend`, `Tape.shift_prepend`, `Tape.prepend_shift_of_take_eq`,
  `Tape.take_prepend_add : (prepend w ω).take (w.length + n) = w ++ ω.take n`,
  `Tape.image_prepend : prepend w '' S = {ω | ω.take w.length = w ∧ shift w.length ω ∈ S}`
- measurability: `measurable_shift`, `measurable_prepend`, `measurableSet_take_mem n P`,
  `measurableSet_take_eq`, `measurableSet_produces`
- `coin_singleton b : coin {b} = 2⁻¹`
- split: `tapeMeasure_take_eq_shift_mem (hw : w.length = k) (hS : MeasurableSet S) :
   tapeMeasure {ω | ω.take k = w ∧ Tape.shift k ω ∈ S} = 2⁻¹ ^ k * tapeMeasure S`
- `tapeMeasure_take_mem_shift_mem (P : Finset (List Bool)) (hP : ∀ w ∈ P, w.length = k) hS :
   ... = P.card * 2⁻¹ ^ k * tapeMeasure S`
- `tapeMeasure_take_eq (hp : p.length = n) : tapeMeasure {ω | ω.take n = p} = 2⁻¹ ^ n`
- `tapeMeasure_image_prepend w hS : tapeMeasure (prepend w '' S) = 2⁻¹ ^ w.length * tapeMeasure S`
- `measurePreserving_shift k`
- semimeasure: `M_nil`, `M_le_one`, `Produces.mono`, `M_mono_prefix`, `M_append_le`,
  `MonoMachine.run_take_prefix`, `Produces.disjoint_singleton`, `sum_M_append_singleton_le`
- dominance: `Simulates.dominates`, `Universal.dominates`, `Universal.mutual_dominance`
- Armstrong P_L: `tapeMeasure_exists_prefix_mem`, `IsProgramMachine`,
  `M_eq_tsum_of_programMachine` (h ≠ []), witness `firstBit`, `isPrefixFree_bits`,
  `isProgramMachine_firstBit`.

## Findings
- For h = [] the semimeasure gives M U [] = 1 always, while Armstrong's P_L([]) is the Kraft sum
  Σ_{q∈D} 2^{-|q|} ≤ 1. So `M = P_L` holds exactly for nonempty h only.
- `IsProgramMachine` is a hypothesis on a given computable `U` (not a constructor), so no
  computability side conditions on D/out are needed; `firstBit` shows it is satisfiable.

## Quest 2 (quality pass + semicomputability), 2026-11-30
- Basic.lean: `module` + `public import Mathlib` + `@[expose] public section` (kills the module
  warning); `coin := ProbabilityTheory.bernoulliMeasure true false ⟨2⁻¹, _, _⟩` (non-deprecated);
  docs. No other definition changed.
- Measure.lean: `coin_singleton` reproved for the new coin; new `Tape.take_add`, `bitWords`
  (+ `mem_bitWords`, `nodup_bitWords`, `length_bitWords`), `produces_nil`,
  `tapeMeasure_take_mem_and_shift_mem` (independence for ANY set of words),
  `tapeMeasure_take_mem` (count formula), `measurePreserving_shift` now one line via
  `Measure.map_infinitePi_infinitePi_of_inj`, instance `M_firstBit_true`.
- LDependence.lean: all `ldep_*` measure duplicates deleted; uses Measure API. Headline names
  unchanged. Helpers renamed `tendsto_inv_two_pow_mix`, `abs_mix_div_sub_div_le`; switch set lemma
  `produces_switch`.
- Semicomputable.lean (new): `LowerSemicomputable`, `prefixCount`, `computable_prefixCount`,
  `M_eq_iSup_prefixCount`, `monotone_prefixCount_mul`, `lowerSemicomputable_M`,
  `Computable.list_countP`, `primrec_bitWords`, worked examples.
- Curated linters (flexible, multiGoal, longLine, cdot, lambdaSyntax, refine, unusedSectionVars,
  docPrime, show, native) clean on Measure/LDependence/Semicomputable. `linter.all` is dominated
  by minImports/upstreamable/tactic-analysis noise and very slow; not used as the gate.
- Non-computability of M: not attempted (needs a halting reduction against a fixed universal U).

## Quest 3: Convergence.lean (Solomonoff 1978 / Hutter 2005 §3.2), DONE
- `two_mul_sq_le_binaryKL` (binary Pinsker, via monotoneOn/antitoneOn of deriv on the gap),
  `two_mul_sq_le_kl_sub` (against a subprobability), `kl_step` (chain rule + Pinsker per word).
- `IsBitMeasure`, `IsBitSemimeasure`, `condFalse`, `wordsOfLength`, `expectedSqError`, `logRatio`.
- `sum_expectedSqError_le`: hμ hν (0 < c) (∀ x, c μ x ≤ ν x) → Σ_{t<n} E ≤ log(1/c)/2.
- `sum_expectedSqError_M_le`: Simulates U T w → IsBitMeasure (M T ·).toReal →
  Σ_{t<n} E ≤ |w| * log 2 / 2.
- Instance: `copyMachine`, `M_copyMachine`, `isBitMeasure_M_copy`, `exists_bound_universal_copy`.

## Quest 4: Decomposition.lean (world/bridge/life as a real machine), DONE
- `PrefixDecoder P X` (run : P → List Bool → Option (X × ℕ), le_length, stable, Computable₂),
  `ParamMachine P α`, `PrefixDecoder.codesOf/weight`, `isPrefixFree_codes`.
- `seqEvent`, `tapeMeasure_seq` (independence of consecutive segments, any decoder).
- `afterWorld`, `compositeRun`, `composite Wd Bd L : MonoMachine α`.
- `worldEvent`, `bridgeEvent`, `worldMeasure`, `bridgeOf`, `lifeKernel`.
- `tapeMeasure_produces_inter_worldEvent`, `M_composite` (h ≠ []), `post_eq_cond_composite`,
  `Simulates.dominates_joint`, `Universal.dominates_joint`.
- Instances: `bitDecoder`, `weight_bitDecoder`, `coinComposite`, `M_coinComposite`;
  `fixedDecoder`; `Incubator.incWorld/incBridge/incLife`, `incubator_run_eq_composite`,
  `M_incubator_eq_joint`.
