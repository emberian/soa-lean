# lane C (ldep) notes

Status: DONE, both files green, `lake build SOA.Solomonoff.LDependence` succeeds (oleans built
for Combinators and LDependence). Logs: lanes/ldep/comb.log, lanes/ldep/ldep.log.

## Combinators.lean
- Simulates.trans, Simulates.universal
- switchRun / switch k U D (run p = [] if |p|<k; U.run (drop k p) if take k p = zeros; else D.run (drop k p))
- switch_run_append, switch_run_of_lt, switch_simulates, switch_universal
- helper: ldep_prepend_append, ldep_take_prepend, ldep_take_prepend_of_le

## LDependence.lean
- M_switch, tendsto_cond_switch, universal_cond_unconstrained, cond_switch_error (quantitative)
- local measure facts (proved here because Measure.lean was absent at start):
  ldep_shift, ldep_take_add, ldep_measurableSet_take(_of), ldep_measurableSet_produces,
  ldep_measurable_shift(_of), ldep_map_shift, ldep_measure_shift_preimage,
  ldep_indep_take_shift (via iIndepFun_infinitePi + indep_iSup_of_disjoint),
  ldep_measure_zeros, ldep_M_le_one, ldep_M_append_le

## Dedup TODO (against lane A's Measure.lean as seen 05:2x)
ldep_shift = Tape.shift; ldep_measurableSet_produces = measurableSet_produces;
ldep_M_le_one = M_le_one; ldep_M_append_le = M_append_le; ldep_take_prepend ~ Tape.take_prepend_add;
ldep_indep_take_shift ~ tapeMeasure_take_mem_shift_mem / tapeMeasure_take_eq_shift_mem;
ldep_map_shift ~ measurePreserving_shift.

## Warning
One deprecation warning: `PMF.bernoulli` (deprecated in this Mathlib) is unavoidable when computing
`coin {false}` because frozen Basic.lean defines `coin` with it.
