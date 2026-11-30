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
