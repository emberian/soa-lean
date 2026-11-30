# lane C (ldep) notes

## Quest 1 (DONE): Combinators.lean, Solomonoff/LDependence.lean
See earlier report. Dedup TODO vs Measure.lean: ldep_shift=Tape.shift, ldep_measurableSet_produces,
ldep_M_le_one=M_le_one, ldep_M_append_le=M_append_le, ldep_take_prepend~Tape.take_prepend_add,
ldep_indep_take_shift~tapeMeasure_take_mem_shift_mem, ldep_map_shift~measurePreserving_shift.

## Quest 2: InfoCriterion / Multiverse / Forgetful (world level)
- Local post.md does NOT contain the 09:11 edit sentence; used the coordinator's quote.
- InfoCriterion: law of (C, G=aux, X=loc, S=stream) as finite Measure; GIrrelevant = Mathlib IndepFun
  under cond measure. gIrrelevant_iff = 2x2 minors. slot & census both satisfy G⊥(X,S)|T;
  cond laws given C are EQUAL (cond_law_slot_eq_census); tracking bridge (reads G) violates it, answer 1/2.
  X-reading: shared history -> loc uncertain; A-only -> not, any bridge; §1.8 = Sailor under any bridge.
  Separator: existence informative about coin (labelPost_eq_existence, halfer_iff_existence_uninformative).
  Gemini (a): true for G-blind bridges, FALSE "under every bridge" (tracking). (b): confirmed.
- Multiverse: region-address bridge (weight mu{v}) and copy-address bridge (1/n) give exact equality of
  joint weights; free addresses give factor card V / n; global census = per-world census iff constant
  reference class size (counterexample 3/4 vs 2/3); copied census always agrees.
- Forgetful: death 2/3, merger 1/2 (census weights); slot weights 1/2 and 1/3; mass loss lemma.
- Added instances Fintype/MeasurableSpace/DiscreteMeasurableSpace for SOA.Coin, SOA.Side in InfoCriterion.lean
  (SOA.lean derives neither); if SOA.lean later derives Fintype, drop mine.
